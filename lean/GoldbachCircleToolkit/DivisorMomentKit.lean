import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.NumberTheory.Divisors

/-!
# Reciprocal moments of the divisor count

Write τ(n) for the number of positive divisors of n. For positive N and
natural k, the sum of τ(n)^k/n up to N is at most (1 + log N)^(2^k).

Each divisor d of n determines the pair (d, n/d). Submultiplicativity
bounds the contribution of each pair, and extending the sum to the
whole square [1,N] × [1,N] gives the square of the previous moment.

Original formalization by githubofhuo with OpenAI GPT-6 via Codex CLI 0.177.3.
Released under the Apache License 2.0. See LICENSE.
-/

namespace GoldbachCircleToolkit.DivisorMoment
open Finset

/-- Every divisor of a product splits into two divisors, without a coprimality restriction. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let S := a.divisors ×ˢ b.divisors
  have hs : (a*b).divisors ⊆ S.image (fun x => x.1*x.2) := by
    intro d hd
    obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact mem_image.mpr ⟨⟨u,v⟩, mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul h0⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul h0⟩⟩, he.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

/-- The harmonic sum provides the initial bound at order zero. -/
theorem harmonic_le {N : ℕ} (hn : 1 ≤ N) :
    (∑ q ∈ Icc 1 N, (1:ℝ)/q) ≤ 1 + Real.log N := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h₀ : (0:ℝ) < n := by exact_mod_cast hn
    have hstep := Real.log_le_sub_one_of_pos (div_pos h₀ (by positivity : (0:ℝ) < n+1))
    rw [Real.log_div h₀.ne' (by positivity)] at hstep
    have he : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by
      rw [← add_div,div_self (by positivity)]
    have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext q
      simp only [mem_insert,mem_Icc]
      omega
    rw [hi,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    linarith only [ih,hstep,he]

/-- Increasing the order by one costs at most a squaring of the preceding moment. -/
theorem moment_succ_le_sq (N k : ℕ) :
    (∑ q ∈ Icc 1 N, (q.divisors.card:ℝ)^(k+1) / q) ≤
      (∑ q ∈ Icc 1 N, (q.divisors.card:ℝ)^k / q)^2 := by
  let f (q : ℕ) := (q.divisors.card:ℝ)^k / q
  let U := (Icc 1 N).sigma Nat.divisors
  let g (x : Σ _ : ℕ, ℕ) := (x.2, x.1/x.2)
  have hleft : Set.LeftInvOn (fun x : ℕ × ℕ => ⟨x.1*x.2,x.1⟩) g ↑U := by
    rintro ⟨q,d⟩ hx
    obtain ⟨_,hd⟩ := mem_sigma.mp hx
    dsimp only [g]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  calc
    _ = ∑ q ∈ Icc 1 N, ∑ _ ∈ q.divisors, f q := by
      refine sum_congr rfl fun q _ => ?_
      rw [sum_const,nsmul_eq_mul,pow_succ',mul_div_assoc]
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, f x.1 * f x.2 := by
      rw [sum_sigma' (σ := fun _ => ℕ)]
      refine sum_le_sum_of_injOn g hleft.injOn ?_ ?_ (fun _ _ _ => by unfold f; positivity)
      · intro y hy
        obtain ⟨⟨q,d⟩,hx,rfl⟩ := mem_image.mp hy
        obtain ⟨hq,hd⟩ := mem_sigma.mp hx
        obtain ⟨h₀,hN⟩ := mem_Icc.mp hq
        have hh := Nat.dvd_of_mem_divisors hd
        have hd₀ := Nat.pos_of_dvd_of_pos hh h₀
        have hdq := Nat.le_of_dvd h₀ hh
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd₀,hdq.trans hN⟩,
          mem_Icc.mpr ⟨Nat.div_pos hdq hd₀,(Nat.div_le_self q d).trans hN⟩⟩
      · rintro ⟨q,d⟩ hx
        obtain ⟨_,hd⟩ := mem_sigma.mp hx
        have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have hτ := card_divisors_mul_le d (q/d)
        rw [he] at hτ
        dsimp only [f,g]
        rw [div_mul_div_comm,← Nat.cast_mul,he,← mul_pow,← Nat.cast_mul]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hτ) _) (by positivity)
    _ = _ := by rw [sum_product,sq,sum_mul_sum]

/-- A bound for the reciprocal divisor moment of every natural order. -/
theorem moment_le {N : ℕ} (hn : 1 ≤ N) (k : ℕ) :
    (∑ q ∈ Icc 1 N, (q.divisors.card:ℝ)^k / q) ≤ (1 + Real.log N)^(2^k) := by
  induction k with
  | zero => simpa using harmonic_le hn
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul]
    exact (moment_succ_le_sq N k).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ih 2)

end GoldbachCircleToolkit.DivisorMoment
