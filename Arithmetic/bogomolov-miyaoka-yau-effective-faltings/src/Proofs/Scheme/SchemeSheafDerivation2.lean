import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs2738
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential AuxStruct314

section
variable {X : Scheme.{0}} [IsIntegral X]

lemma alg_hom_lem_148 {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma aux_lem_8732 {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

lemma aux_iff_lem_2058 {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ aux_sym_5398 (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => alg_hom_lem_148 hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (aux_lem_8732 hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (aux_lem_8732 hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma aux_lem_133 {z : X} {a b : X.functionField} (ha : AuxNs5534 z a) (hb : AuxNs5534 z b) :
    AuxNs5534 z (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

lemma aux_lem_15727 {z : X} {a : X.functionField} (ha : AuxNs5534 z a) : AuxNs5534 z a⁻¹ :=
  ⟨inv_ne_zero ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

lemma aux_sym_4654 (hl : schemeDef_69) {z : X} {u v p q : X.functionField} (hu : u ∈ aux_sym_5398 z)
    (aux_sym_6589 : v ∈ aux_sym_5398 z) (hp : p ∈ aux_sym_5398 z) (hq : q ∈ aux_sym_5398 z)
    (hw : AuxNs5534 z (u * p - v * q)) : AuxNs5534 z p ∨ AuxNs5534 z q := by
  by_contra h
  rw [not_or] at h
  have vp : AuxNs4283 z p := by
    by_contra H
    exact h.1 ((((hl X).1 p).2.2 z hp).2 H)
  have aux_sym_10744 : AuxNs4283 z q := by
    by_contra H
    exact h.2 ((((hl X).1 q).2.2 z hq).2 H)
  obtain ⟨m, hm, rfl⟩ := vp
  obtain ⟨n, hn, rfl⟩ := aux_sym_10744
  obtain ⟨u', rfl⟩ := RingHom.mem_range.1 hu
  obtain ⟨v', rfl⟩ := RingHom.mem_range.1 aux_sym_6589
  have h_step_17180 : AuxNs4283 z (algebraMap _ X.functionField u' * algebraMap _ _ m -
      algebraMap _ _ v' * algebraMap _ _ n) :=
    ⟨u' * m - v' * n, Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hn),
      by rw [map_sub, map_mul, map_mul]⟩
  exact (((hl X).1 _).2.2 z hw.2.1).1 hw h_step_17180

end

lemma aux_iff_lem_451 (hl : schemeDef_69) (Φ : AuxStruct314) (χ : Φ.AuxStruct121) (z : Φ.X) (hz : z ∈ χ.U) :
    Φ.auxDef_118 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a) := by
  have hce := χ.unit z hz
  have hcz : Φ.c z ≠ 0 := (div_ne_zero_iff.1 hce.1).2
  have he : χ.e ≠ 0 := (div_ne_zero_iff.1 hce.1).1
  have h_step_41252 : ∀ a : Γ(Φ.X, χ.U), _ := fun a => (hl Φ.X).2.2 χ.U χ.mem a z hz
  constructor
  · rintro ⟨f, hf, e₀, h_step_44231, he₀⟩
    set y := χ.affine.primeIdealOf ⟨z, hz⟩
    have hp : χ.affine.fromSpec y = z := χ.affine.fromSpec_primeIdealOf ⟨z, hz⟩
    rw [← hp] at hf
    obtain ⟨b, s, hs, rfl⟩ := (aux_iff_lem_2058 χ.affine χ.mem y (hp ▸ hz) _).1 hf
    have hzs : z ∈ Φ.X.basicOpen s := by
      have : y ∈ χ.affine.fromSpec ⁻¹ᵁ Φ.X.basicOpen s := by
        rw [χ.affine.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ _).2 hs
      rw [← hp]
      exact this
    have hS := (h_step_41252 s).2.2 hzs
    have hb : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem b) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) * χ.e) • Φ.θ := χ.slope b
    have hs' : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem s) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) * χ.e) • Φ.θ := χ.slope s
    unfold AuxNs215 at h_step_44231
    rw [← div_eq_mul_inv, Derivation.leibniz_div] at h_step_44231
    rw [hb, hs', smul_smul, smul_smul, ← sub_smul, smul_smul] at h_step_44231
    have heq := smul_left_injective Φ.K Φ.ne h_step_44231
    simp only at heq
    have hw : AuxNs5534 z (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
        Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s)) := by
      have aux_sym_1515 : Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
          Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) =
          e₀ * (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem s) *
            (χ.e / Φ.c z)⁻¹ := by
        have hs0 := hS.1
        field_simp at heq ⊢
        linear_combination heq
      rw [aux_sym_1515]
      exact aux_lem_133 (aux_lem_133 he₀ (aux_lem_133 hS hS)) (aux_lem_15727 hce)
    rcases aux_sym_4654 hl (h_step_41252 s).1 (h_step_41252 b).1 (h_step_41252 _).1 (h_step_41252 _).1 hw with h | h
    · exact ⟨b, (h_step_41252 _).2.1 h⟩
    · exact ⟨s, (h_step_41252 _).2.1 h⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, (h_step_41252 a).1, Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * (χ.e / Φ.c z), ?_,
      aux_lem_133 ((h_step_41252 _).2.2 ha) hce⟩
    have h : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem a) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * χ.e) • Φ.θ := χ.slope a
    unfold AuxNs215
    rw [h]
    congr 1
    field_simp

end AuxNs2738

theorem AuxNs2738 : auxDef_7987 := by
  intro _ hl _ Φ
  have h3 := _root_.aux_sym_5167.AuxNs2369.AuxNs409.AuxNs2738.aux_iff_lem_451 hl Φ
  have h1 : IsOpen {z | Φ.auxDef_118 z} := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨χ, h_step_13314⟩ := Φ.aux_lem_7012 z
    obtain ⟨a, ha⟩ := (h3 χ z h_step_13314).1 hz
    exact ⟨Φ.X.basicOpen (U := χ.U) (χ.δ a),
      fun w hw => (h3 χ w (Φ.X.basicOpen_le _ hw)).2 ⟨a, hw⟩, (Φ.X.basicOpen _).isOpen, ha⟩
  refine ⟨h1, ?_, h3⟩
  have hc : IsClosed (Φ.π '' {z | ¬ Φ.auxDef_118 z}) := Φ.π.isClosedMap _ h1.isClosed_compl
  convert hc.isOpen_compl using 1
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and,
    AuxStruct314.auxDef_13980]
  constructor
  · intro h z hz hzt
    exact hz (h z hzt)
  · intro h z hzt
    by_contra hz
    exact h z hz hzt

end aux_sym_5167.AuxNs2369.AuxNs409
