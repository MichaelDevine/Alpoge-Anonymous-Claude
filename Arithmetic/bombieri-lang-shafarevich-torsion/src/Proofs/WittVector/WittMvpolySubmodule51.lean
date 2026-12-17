import Proofs.WittVector.WittMvpolyMatrix22
import Proofs.WittVector.WittPrimeFinset2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace AuxNs312

variable {K S σ : Type} [Field K] [CommRing S] [Algebra K S]

private def auxDef_12672 (Φ : ℤ → Submodule K S) (ω : σ → ℤ) (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ S) where
  F d :=
    { carrier := {f | ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d)}
      add_mem' := fun {a b} ha hb I => by
        have e : (a + b).coeff I = a.coeff I + b.coeff I := by simp
        rw [e]
        exact add_mem (ha I) (hb I)
      zero_mem' := fun I => by simp
      neg_mem' := fun ha I => by rw [coeff_neg]; exact neg_mem (ha I) }
  one I := by
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  mul {x y a b} ha hb I := by
    classical
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' : q.1 + q.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h := hmul _ _ (Submodule.mul_mem_mul (ha q.1) (hb q.2))
    rw [← hq', map_add]
    convert h using 2
    ring

private theorem coeff_finsupp_iff_of_mvpoly_lem_3 {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {d : ℤ} {f : MvPolynomial σ S} :
    f ∈ (auxDef_12672 Φ ω h1 hmul).F d ↔ ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d) :=
  Iff.rfl

private theorem mono_of_submodule_lem {Φ : ℤ → Submodule K S} (hΦ : Monotone Φ) (ω : σ → ℤ)
    (h1 : (1 : S) ∈ Φ 0) (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) :
    Monotone (auxDef_12672 Φ ω h1 hmul).F := fun d e hde f hf I =>
  hΦ (by linarith) (coeff_finsupp_iff_of_mvpoly_lem_3.mp hf I)

private theorem sum_prod_mem_of_finset_lem_7 {R ι : Type} [CommRing R] (Ψ : aux_sym_6310.aux_sym_6440 R) (t : Finset ι) (f : ι → R)
    (d : ι → ℤ) (h : ∀ i ∈ t, f i ∈ Ψ.F (d i)) : ∏ i ∈ t, f i ∈ Ψ.F (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem coeff_finsupp_iff_of_witt_lem {p : ℕ} {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {m : ℕ} {γ : ℤ} {a : WittVector p (MvPolynomial σ S)} :
    aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs3116 p (auxDef_12672 Φ ω h1 hmul) 2 (-γ) m a ↔
      ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j)) := by
  refine forall₂_congr fun j _ => ?_
  rw [coeff_finsupp_iff_of_mvpoly_lem_3]
  refine forall_congr' fun I => ?_
  rw [show Finsupp.weight ω I + (-γ + ((2 : ℕ) : ℤ) * j) * (p : ℤ) ^ j
      = Finsupp.weight ω I - p ^ j * (γ - 2 * j) by push_cast; ring]

end AuxNs312

open AuxNs312 in
theorem aux_sym_9237 : AuxNs312 := by
  intro p _ m K S κ _ _ _ _ Φ ω hΦ h1 hmul N
  rcases subsingleton_or_nontrivial S with hS | hS
  · have aux_sym_3246 : ∀ (x : S) d, x ∈ Φ d := fun x d => by
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    exact ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => aux_sym_3246 _ _, fun _ _ _ => aux_sym_3246 _ _⟩,
      fun _ _ _ _ _ _ => fun _ _ _ => aux_sym_3246 _ _, fun _ _ _ _ _ _ => aux_sym_3246 _ _⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set h_step_37688 := auxDef_12672 Φ ω h1 hmul
  obtain ⟨Ψ, -, hΨ⟩ := (aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_26 p (AuxStruct4 S fun _ : κ => m + 1) h_step_37688 2 m
    (mono_of_submodule_lem hΦ ω h1 hmul)).1
  have hN : ∀ γ a, N γ a ↔ a ∈ Ψ.F (-γ) := fun γ a => by
    rw [hΨ, coeff_finsupp_iff_of_witt_lem]
  refine ⟨fun γ a b ha hb => ⟨?_, ?_⟩, fun γ γ' a b ha hb => ?_, fun ι γ η hη I' I => ?_⟩
  · rw [hN] at ha hb ⊢
    exact add_mem ha hb
  · rw [hN] at ha ⊢
    exact neg_mem ha
  · rw [hN] at ha hb ⊢
    rw [neg_add]
    exact Ψ.mul ha hb
  · have hmem : ∀ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v ∈
        h_step_37688.F (I' v * -((p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2))) := by
      intro v _
      refine h_step_37688.pow ?_ _
      rw [coeff_finsupp_iff_of_mvpoly_lem_3]
      intro J
      have := hη v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2) J
      convert this using 2
      ring
    have h := coeff_finsupp_iff_of_mvpoly_lem_3.mp (sum_prod_mem_of_finset_lem_7 h_step_37688 I'.support _ _ hmem) I
    have e : ev K (fun _ : ι => m + 1) η (monomial I' (1 : K))
        = ∏ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v := by
      simp [ev, aeval_monomial, Finsupp.prod]
    rw [e]
    convert h using 2
    rw [sub_eq_add_neg]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nsmul_eq_mul]
    ring

end aux_sym_5167.AuxNs1036
