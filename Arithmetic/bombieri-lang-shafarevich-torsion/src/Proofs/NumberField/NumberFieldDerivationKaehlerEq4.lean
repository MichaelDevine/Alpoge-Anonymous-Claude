module
public import Proofs.NumberField.NumberFieldKaehlerFinrank
public import Proofs.NumberField.NumberFieldKaehlerFinrank2
public import Proofs.NumberField.NumberFieldLocalizationSubalgebra
public import Proofs.NumberField.NumberFieldMvpolyIdeal2
public import Proofs.Submodule.SubmoduleIdealLocalRingIff

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6232

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem eq_of_subring_sum_lem_3 (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (aux_sym_6589 : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c h_step_29086 hc using aux_sym_6589
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have aux_sym_4595 : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [aux_sym_4595]
    have aux_sym_8200 : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => h_step_29086 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have h_step_3546 := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem aux_sym_8200 (intCast_mem O _), ?_⟩
      rw [he, h_step_3546, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem sum_eq_of_subring_lem (O : Subring K) (B : Set K) (h_step_48952 : B ⊆ O) (hO : auxDef_8926 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, h_step_16278, rfl⟩ := hO y hy
  obtain ⟨aux_sym_3044, hcb, h_step_46571⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * aux_sym_3044 j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem h_step_16278 (h_step_48952 (hcb j)))
      (O.mul_mem (O.mul_mem (h_step_48952 hb) (O.neg_mem (O.mul_mem h_step_16278 h_step_16278))) (h_step_48952 (hcs j)))
  · rw [Derivation.leibniz, hinv, h_step_46571, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem eq_of_subring_sum_lem (O : Subring K) (B : Set K) (h_step_48952 : B ⊆ O) (hO : auxDef_8926 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : RegularOnInternal L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := eq_of_subring_sum_lem_3 O t _ fun i =>
      sum_eq_of_subring_lem O B h_step_48952 hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem aux_lem_29625 (hD : numberFieldKaehlerFinrankDef) (hF : numberFieldSubalgebraDef_2) (hN : AuxNs5260)
    (hK : subringDef_13) : AuxNs6232 := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, h_step_20935, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → auxDef_8926 (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O h_step_48952 aux_sym_6589 hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB h_step_48952 hfr
    exact eq_of_subring_sum_lem O.toSubring B h_step_48952 hfr t ht ω (hreg O ⟨aux_sym_6589, h1, h2⟩ h_step_48952)
  have h_step_43002 := hB.2.1
  have htop : auxDef_8926 (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, h_step_46737⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [h_step_46737, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨h_step_46910, hInt⟩ := hN L K B hB
      obtain ⟨O, h_step_48952, aux_sym_6589, hfr, h_step_30374⟩ := hK K B.toSubring h_step_46910 hInt h_step_43002 h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => h_step_48952 (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => h_step_48952 hx) aux_sym_6589 hfr
      have : h₀ = h := smul_left_injective K hη (h_step_46737.symm.trans hω)
      exact h_step_30374 (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, h_step_20935⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact h_step_46737

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6232

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

public theorem aux_lem_2021 : AuxNs6232 :=
  AuxNs6232.aux_lem_29625 AuxNs6232.aux_lem_29978 AuxNs6232.aux_lem_8336
    AuxNs6232.aux_lem_5399 AuxNs6232.aux_lem_653

end aux_sym_5167.aux_sym_6953.AuxNs4886
