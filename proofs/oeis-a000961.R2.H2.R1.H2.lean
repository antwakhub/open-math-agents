import OMAReductions.R_oeis_a000961_R2_H2_R1

open Finset

private lemma mass_bound (T : Finset ℕ) (hT : ∀ r ∈ T, (1 : ℤ) ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx1 : (1 : ℤ) ≤ x := hT x (mem_insert_self x s)
    have hs1 : ∀ r ∈ s, (1 : ℤ) ≤ r := fun r hr => hT r (mem_insert_of_mem hr)
    have hih := ih hs1
    rw [prod_insert hx, prod_insert hx, sum_insert hx, erase_insert hx]
    have hsum : ∑ r ∈ s, ∏ q ∈ (insert x s).erase r, (q : ℤ) =
        (x : ℤ) * ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hxr : x ≠ r := fun h => hx (h ▸ hr)
      rw [erase_insert_of_ne hxr, prod_insert (fun h => hx (mem_of_mem_erase h))]
    rw [hsum]
    have hSnonneg : 0 ≤ ∑ r ∈ s, ∏ q ∈ s.erase r, (q : ℤ) :=
      sum_nonneg fun r _ => prod_nonneg fun q hq => by linarith [hs1 q (mem_of_mem_erase hq)]
    nlinarith

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hall
  exact mass_bound T fun r hr => by
    exact_mod_cast (hall r hr).1.one_le
