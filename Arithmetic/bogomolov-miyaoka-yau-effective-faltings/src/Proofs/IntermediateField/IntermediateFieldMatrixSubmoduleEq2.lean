import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace aux_sym_3229

theorem aux_lem_29337 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) : M.AuxStruct4 (S.aux_sym_2786 β) = M.AuxStruct4 β := by
  ext a
  simp only [AuxStruct121.AuxStruct4, AuxStruct121.Over, S.aux_sym_5386, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem alg_hom_eq_lem_139 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    aux_sym_7793 κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [aux_sym_7793, Pi.single_apply, Algebra.smul_def]

theorem sum_eq_lem_69 {F : Type} [Field F] {ρ : ℕ} (aux_sym_10304 x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (aux_sym_10304 * (x / g * l j)) = aux_sym_10304 * x * (q / g) + aux_sym_10304 * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (aux_sym_10304 * (x / g * l j)) = aux_sym_10304 * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem aux_sym_3648 {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = aux_decl_102 a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [aux_decl_102, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem aux_eq_lem_2808 {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • aux_decl_102 a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [aux_decl_102, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end aux_sym_3229

open aux_sym_3229 in
theorem aux_sym_7559 : auxDef_14105 := by
  intro k aux_sym_3262 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := aux_sym_3262.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with h_step_20118
  obtain ⟨aux_sym_4684, hdt, hdc, hlift⟩ := hE.lift
  have h_step_12533 : aux_sym_4684 τ = 1 := by simp [h_step_20118, hdt, hdc]
  have h_step_31128 : τ ≠ 0 := fun h => by simp [h] at h_step_12533
  have h_step_8896 : algebraMap Ω F τ ≠ 0 := by simpa using h_step_31128
  have h_step_16164 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_step_12533, map_one]
  have h_step_28888 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_step_20148 : G β ≠ 0 := hG.aux_sym_1281.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have aux_sym_2965 : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at aux_sym_2965; exact h_step_20148 aux_sym_2965
  have hu : G β / i'.s ∈ V := (aux_lem_474 V hs0).1 aux_sym_2965.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • aux_decl_102 E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • aux_decl_102 E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • aux_decl_102 E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • aux_decl_102 E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, h_step_14165⟩ := hd.base
    have := hdl _ ⟨j, hj, h_step_14165⟩ z hz
    convert this using 1
    simp only [aux_decl_102, h_step_16164, h_step_28888, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.aux_sym_2786 β) → ∀ a ∈ M.AuxStruct4 β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [aux_lem_29337] at ha)
  have h_step_13826 : ∀ β', (β' = β ∨ β' = S.aux_sym_2786 β) → aux_sym_7793 E.κ (G β • aux_sym_10943 E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : aux_sym_4166 M P β' ∈ V := by
      unfold aux_sym_4166; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with h_step_12248
    set q := E.a p / E.X.D p with h_step_4024
    set gen := M.gen E.X β' with h_step_31960
    set A : F := ∑ j, E.κ j • lam β' j with h_step_53407
    have hw0 := hO _ (hc.lift β')
    set aux_sym_6643 := τ • (A - q) / gen with h_step_42164
    have hsplit : aux_sym_7793 E.κ (G β • aux_sym_10943 E.X M P lam β') =
        (G β * aux_sym_4166 M P β') • (q / gen, 1 / gen) + (G β * (aux_sym_4166 M P β' * aux_sym_6643 / algebraMap Ω F τ), 0) := by
      simp only [aux_sym_7793, aux_sym_10943, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [h_step_42164, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, h_step_53407]
        exact sum_eq_lem_69 _ _ _ _ _ _ _ h_step_8896
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.aux_decl_114
    · have hgen : gen = p / E.X.D p := by simp [h_step_31960, AuxStruct121.gen, hn, h_step_12248]
      rcases aux_sym_3648 E.a E.X.D p q h_step_4024 with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, h_step_14165⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, h_step_14165⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, h_step_40608, h_step_12153, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ h_step_40608)
      have h_step_1004 : j.φ ≠ 0 := fun h => h_step_12153 (by simp [h])
      rw [aux_eq_lem_2808 E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) h_step_8896 h_step_1004 h_step_12153
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ h_step_40608) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {aux_sym_10943 E.X M P lam β, aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)}), aux_sym_7793 E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [alg_hom_eq_lem_139]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact h_step_13826 β (.inl rfl)
      · exact h_step_13826 _ (.inr rfl)
  have hmem : i.g ∈ aux_sym_5846 (aux_sym_7356 d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {aux_sym_10943 E.X M P lam β, aux_sym_10943 E.X M P lam (S.aux_sym_2786 β)})), aux_sym_7793 E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : aux_sym_7793 E.κ (0 : aux_sym_5458 F ρ) = 0 := by ext <;> simp [aux_sym_7793]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← aux_eq_lem_9958, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : aux_sym_7793 E.κ (a • x) = a • aux_sym_7793 E.κ x := by
      change linearMapFinsetDef_5 E.κ ((a : F) • x) = (a : F) • linearMapFinsetDef_5 E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end aux_sym_5167.AuxNs6225.AuxNs18
