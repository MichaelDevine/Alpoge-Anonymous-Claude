import Proofs.MvPolynomial.MvpolyMatrixAlgHomLe
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1324
open MvPolynomial AuxNs6291
open scoped Classical

def auxDef_2352 (Γ : AuxStruct121) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.aux_sym_204 W) (Γ.aux_sym_204 W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, AuxNs5212.aux_lem_20965 AuxNs5212.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem of_complex_lem_857 {Γ : AuxStruct121} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : AuxNs3301 Γ W' a)
    (f : ∀ π, W π → W' π) : AuxNs3301 Γ W fun π x w => a π x (f π w) := AuxNs3931.pull h (auxDef_2352 Γ f)

def aux_sym_5633 (aux_sym_7773 : AuxNs2638) {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (aux_sym_7773.aux_sym_4124 ℂ K f h).choose, (aux_sym_7773.aux_sym_4124 ℂ K f h).choose_spec⟩

theorem alg_hom_complex_ne_lem {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hK : AlgHomComplexStruct) (h_step_28935 : auxDef_4562)
variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
include hD hT hK h_step_28935

theorem sum_of_complex_lem_29 (hC : AuxNs4528 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (aux_sym_5952 : AuxNs1384 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : AuxNs5427 Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : AuxNs3301 Γ J a) :
    AuxNs3672 Γ C fun π x => ∑ j, a π x j • φ π x j :=
  sum_lem_26 hD hT hK h_step_28935 hC aux_sym_5952 (φ := fun π x j => a π x j • φ π x j)
    (AuxNs5427.intro fun _ ρ j => of_complex_lem_938 hT hK (hC.pull ρ) (AuxNs3301.aux_lem_373 ha ρ j) (AuxNs5427.aux_lem_373 hφ ρ j))

theorem lin_indep_complex_lem_12 (hC : AuxNs4528 Γ C) {J : Γ.P → Type} (aux_sym_5952 : AuxNs1384 J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : AuxNs5427 Γ C J φ) : AuxNs111 Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := aux_sym_5952.1 π; Fintype.ofFinite _
  refine AuxNs111.congr (hD.complex_fld_5 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (sum_of_complex_lem_29 hD hT hK h_step_28935 (hC.pull ρ) (aux_sym_5952.comp ρ.aux_sym_939) (AuxNs5427.pull hφ ρ) ha)
      (aux_lem_19200 hT hK (hC.pull ρ))) (hD.fld_1068 (aux_sym_5952.comp ρ.aux_sym_939) fun _ ρ' j =>
        AuxNs111.congr (hT.eq (AuxNs3301.aux_lem_373 ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem submodule_complex_mem_lem (hC : AuxNs4528 Γ C) {J : Γ.P → Type} (aux_sym_5952 : AuxNs1384 J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : AuxNs5427 Γ C J φ) (hψ : AuxNs3672 Γ C ψ) : AuxNs111 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := aux_sym_5952.1 π; Fintype.ofFinite _
  refine AuxNs111.congr (hD.complex_fld_20 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (sum_of_complex_lem_29 hD hT hK h_step_28935 (hC.pull ρ) (aux_sym_5952.comp ρ.aux_sym_939) (AuxNs5427.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem eq_zero_of_complex_lem_32 (Γ : AuxStruct121) {D : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : AuxNs3301 Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : AuxNs3301 Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have aux_sym_10779 : AuxNs5212 fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (aux_sym_8498.comp (AuxNs5212.aux_decl_341 AuxNs5212.id')).aux_sym_224 fun p => by split_ifs <;> omega
  refine AuxNs3931.congr (hT.ite (hD.pure (Γ := Γ.aux_sym_204 fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat aux_sym_10779) (of_complex_lem_857 ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit h_step_28935 in
include h_step_28935 in
theorem of_complex_lem_641 (h_step_10328 : auxDef_1008) (h_step_49761 : mvpolyAlgHomAevalDef_30) (aux_sym_9300 : AuxNs185) (hC : AuxNs4528 Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : AuxNs3672 Γ C fun π x => (X π x).x) (hφ : AuxNs3672 Γ C φ) :
    AuxNs3672 Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := complex_le_lem_34 h_step_49761 hC
  obtain ⟨aux_sym_538, h_step_18887, h_step_8547⟩ := hX.1
  obtain ⟨ev, h_step_40031, aux_sym_398⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * aux_sym_538 π)
    ((((AuxNs5212.const 2).mul h_step_40031).add ((AuxNs5212.const 2).mul tg)).add ((AuxNs5212.const 2).mul h_step_18887))
    (fun π x => ((h_step_10328 ℂ _).aux_sym_1508 _ _).trans (by
      have := hg π x; have : aux_sym_7568 ℂ (X π x).x ≤ aux_sym_538 π := h_step_8547 π x; have := aux_sym_398 π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have aux_sym_8498 : AuxNs5212 fun π => aux_sym_538 (ρ.par π) + ev (ρ.par π) + 1 := ((h_step_18887.add h_step_40031).add (AuxNs5212.const 1)).comp ρ.aux_sym_939
  refine AuxNs111.congr (hD.complex_fld_5 (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (aux_sym_5331 (aux_sym_538 (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (aux_sym_5331 (aux_sym_538 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < aux_sym_538 (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (aux_sym_5331 (aux_sym_538 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < aux_sym_538 (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (aux_sym_9300 _ _ _ _ (by have : aux_sym_7568 ℂ (X (ρ.par π) (ρ.pt x)).x ≤ aux_sym_538 (ρ.par π) := h_step_8547 _ _; omega)
      (by have := aux_sym_398 (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have aux_sym_2752 := hC.pull (ρ'.trans ρ)
  have h_step_27007 := aux_sym_8498.comp ρ'.aux_sym_939
  have P0 := aeval_of_complex_lem hD hT hK h_step_28935 aux_sym_2752 h_step_27007 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have aux_sym_918 := aeval_of_complex_lem hD hT hK h_step_28935 aux_sym_2752 h_step_27007 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (eq_zero_of_complex_lem_32 hD hT hK h_step_28935 Γ'' h_step_27007 ha 0)
  have aux_sym_3199 := aeval_of_complex_lem hD hT hK h_step_28935 aux_sym_2752 h_step_27007 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (eq_zero_of_complex_lem_32 hD hT hK h_step_28935 Γ'' h_step_27007 ha 1)
  exact AuxNs111.congr (hD.imp (hK.eq aux_sym_2752 P0 (aux_lem_19200 hT hK aux_sym_2752))
    (hK.eq aux_sym_2752 (hK.add aux_sym_2752 aux_sym_918 (hK.mul aux_sym_2752 aux_sym_3199 (hψ.pull ρ'))) (aux_lem_19200 hT hK aux_sym_2752))) fun _ _ => by simp <;> exact Iff.rfl

omit hT h_step_28935 in
theorem exists_of_complex_lem_12 (aux_sym_7773 : AuxNs2638) (h_step_10328 : auxDef_1008) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : AuxNs4528 Γ C) (aux_sym_7413 : AuxNs5212 e) (hb : ∀ π x X, R π x X → ∃ X', aux_sym_7568 ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.aux_decl_235 C π x).K), (AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => (X π x).x) →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : AuxNs111 Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, aux_sym_5633 aux_sym_7773 X.x h = X := fun π x X _ => (h_step_10328 ℂ _).ext _ _ rfl
  refine AuxNs111.congr (exists_of_complex_lem_23 hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (aux_sym_5633 aux_sym_7773 f h)) e hC aux_sym_7413
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, alg_hom_complex_ne_lem X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (aux_sym_5633 aux_sym_7773 (f π x) h))
      (hD.fld_2540 fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => aux_sym_5633 aux_sym_7773 (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, alg_hom_complex_ne_lem X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end AuxNs1324
end aux_sym_5167.aux_sym_7037

