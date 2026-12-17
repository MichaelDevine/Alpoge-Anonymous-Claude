module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.NumberField.NumberFieldPolyLocalization
public import Proofs.NumberField.NumberFieldPlaceFinrankEq21
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq4
public import Proofs.Galois.GaloisIntermediateFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleLe3
public import Proofs.NumberField.NumberFieldMvpolyPolyMem3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly51

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private def auxDef_8952 (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def auxDef_10633 (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def auxDef_2741 (m : ℕ) : ℕ := 4 * m + 2

private def auxDef_4017 (r m e : ℕ) : ℕ := auxDef_2741 m + (e + 1) * auxDef_8952 r m

private def auxDef_9178 (g r m e : ℕ) : ℕ := 4 * auxDef_10633 g r m - auxDef_2741 m - auxDef_4017 r m e

private theorem aux_le_lem_761 {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ auxDef_9178 g r m e ∧
      auxDef_9178 g r m e + auxDef_2741 m + auxDef_4017 r m e = 4 * auxDef_10633 g r m := by
  unfold auxDef_9178 auxDef_4017 auxDef_2741 auxDef_10633 auxDef_8952
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev auxDef_3743 (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ auxDef_13761 g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def auxDef_8769 {g : ℕ} {Γ : Type} {r m : ℕ} : auxDef_3743 g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => auxDef_8952 r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * auxDef_10633 g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![auxDef_2741 m, auxDef_4017 r m e, auxDef_9178 g r m e] j

private theorem aux_lt_lem_318 {g : ℕ} {Γ : Type} {r m : ℕ} (t : auxDef_3743 g Γ r m) : 0 < auxDef_8769 t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [auxDef_8769]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [auxDef_8769]
  · simp only [auxDef_8769, auxDef_8952]; omega
  · simp only [auxDef_8769, auxDef_10633]; omega
  · have := (aux_le_lem_761 (r := r) e.2).1
    fin_cases j <;> simp [auxDef_8769, auxDef_2741, auxDef_4017]
    omega

theorem aux_lt_lem_193 {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (aux_sym_4509 : Type) (_ : Fintype aux_sym_4509) (wt : aux_sym_4509 → ℕ) (aux_sym_1698 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → aux_sym_4509)
      (aux_sym_8720 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → aux_sym_4509) (aux_sym_6531 : ∀ j, wt (inf j) = 40)
      (β : AuxNs4401 ⟨g, hg, Γ, base, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩) (basis : auxDef_13761 g → aux_sym_4509)
      (aux_sym_702 : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        AuxNs1294.AuxNs670 ⟨⟨g, hg, Γ, base, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩, β, basis, aux_sym_702⟩ := by
  classical
  let σ : AuxNs38 := ⟨g, hg, Γ, base, auxDef_3743 g Γ r m, auxDef_8769, aux_lt_lem_318, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : AuxNs4401 σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := auxDef_10633 g r m
      eta := .inr (.inr (.inr (.inl ())))
      fld_2286 := by change auxDef_8952 r m + 1 = _; unfold auxDef_8952; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      aux_sym_10379 := fun _ _ => rfl
      fld_1839 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      fld_136 := fun _ => rfl
      fld_410 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      fld_21 := fun _ e => (aux_le_lem_761 e.2).2 }
  have aux : ∀ l, β.auxDef_11165 l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.aux_sym_4509, σ.h_step_36964, σ.wt, σ.aux_sym_1698, σ.s, σ.aux_sym_8720, σ.inf, σ.aux_sym_6531, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (aux_le_lem_761 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem aux_sym_2482.aux_exists_lem_255 {g d : ℕ} (hg : 2 ≤ g) {X : aux_sym_2482 g d} (hX : X.auxDef_12194 (auxDef_3974 g)) {J : ℝ}
    {e : Fin (aux_sym_8316 g d) → X.K} (he : X.AuxNs63 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : aux_sym_6503 g d, X.polyAlgHomAevalDef_19 e (X.place l hl) la la' ∧ (∃ G, X.AuxNs6201 e la G) ∧
      ∃ G, X.AuxNs6201 e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have h_step_52168 := (X.place l hl).good
  have h_step_47537 : ∀ a, (X.place l hl).reduction.AuxNs6697 X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.aux_decl_422 l hl 4
    rw [← he.fld_2602 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.AuxNs6697 X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (aux_sym_8316 g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.aux_decl_422 l hl 4 := hf
    rw [← he.fld_2602 l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ aux_sym_2928 X.aux_sym_354 X.L := by rw [X.aux_sym_9579]; exact hg
  have h_step_26873 := h_step_52168.submodule_alg_hom_of_sum_lem hx hz (n := 4) (by norm_num) hg2 h_step_47537 hgen
  have hgb : aux_sym_2928 (X.place l hl).aux_sym_1599 (X.place l hl).fld_1608 = g := h_step_52168.aux_sym_9579.symm.trans X.aux_sym_9579
  have hA : (((4 : ℕ) : ℤ) • aux_sym_10661 (X.place l hl).aux_sym_1599
      ((X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (aux_eq_lem_6994 hz.fld_1760).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * aux_sym_2928 (X.place l hl).aux_sym_1599 (X.place l hl).fld_1608 + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, h_step_20624, -⟩ :=
    poly_aeval_le_of_submodule_lem hA hg' (aux_sym_2482.aux_lem_13785 hX hl) le_rfl h_step_26873
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', h_step_20624⟩,
    aux_sym_2482.exists_of_poly_alg_hom_lem_2 he hl hG, aux_sym_2482.exists_of_poly_alg_hom_lem_2 he hl hG'⟩

theorem aux_le_lem_4682 {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : AuxNs1294), s.σ.g = g → s.AuxNs670 → ∀ (Ω : Type) (V : AuxStruct320 s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).AuxNs154 (δ * V.J o))
    {Ω : Type} (X : Ω → aux_sym_2482 g d) (J : Ω → ℝ) (e : ∀ o, Fin (aux_sym_8316 g d) → (X o).K)
    (hX : ∀ o, (X o).auxDef_12194 (auxDef_3974 g)) (aux_sym_5952 : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).AuxNs63 (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).AuxNs154 (δ * J o) := by
  classical
  have h_step_35628 : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).aux_le_lem_10575.trans (aux_sym_5952 o))
  have hcov : ∀ o, ∃ (la la' : aux_sym_6503 g d) (G G' : (X o).F[X][Y]), (X o).AuxNs6201 (e o) la G ∧
      (X o).AuxNs6201 (e o) la' G' ∧ (X o).AuxNs295 (e o) la la' G G' ∧
      ∀ P : aux_sym_360 (X o).aux_sym_354 (X o).L,
        P.aux_sym_61 (algebraMap (X o).K (X o).L (auxDef_11738 (e o) la 0)) + (X o).aux_sym_7840 P ≤ 1 :=
    fun o => aux_sym_2482.aux_lem_18817 hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ aux_sym_6503 g d → aux_sym_6503 g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).AuxNs6201 (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).AuxNs6201 (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).AuxNs6201 (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).AuxNs6201 (e o) (la o) G)
  let aux_sym_5600 : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (polyEvalDef_6 (2 * (8 * g - 8) ^ 2)
      (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ aux_sym_6503 g d → aux_sym_6503 g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => aux_sym_5600 o i = aux_sym_5600 o j)
  refine aux_exists_lem_439 key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).AuxNs154 (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (h_step_35628 o)))) ?_
  rintro ⟨γ₀, aux_sym_5058⟩
  by_cases aux_sym_8036 : ∃ o, key o = (γ₀, aux_sym_5058)
  swap
  · exact ⟨1, one_pos, fun o ho => (aux_sym_8036 ⟨o, ho⟩).elim⟩
  obtain ⟨h_step_41578, h_step_48948⟩ := aux_sym_8036
  obtain ⟨r, first, h_step_35130⟩ := aux_iff_lem_1528 aux_sym_5058
  have h_step_48187 : ∀ o, key o = (γ₀, aux_sym_5058) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, aux_sym_5058) → ∀ i j, aux_sym_5058 i j ↔ aux_sym_5600 o i = aux_sym_5600 o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have aux_sym_4352 : 2 ≤ r := by
    obtain ⟨-, aux_sym_3246⟩ := h_step_35130 _ (aux_sym_5600 h_step_41578) (hpat h_step_41578 h_step_48948)
    obtain ⟨k₀, hk₀⟩ := aux_sym_3246 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := aux_sym_3246 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [aux_sym_5600] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨aux_sym_4509, _, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531, β, basis, aux_sym_702, h_step_44835, h_step_38061, h_step_31574⟩ :=
    aux_lt_lem_193 hg (Fin 2 ⊕ aux_sym_6503 g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : AuxNs1294 := ⟨⟨g, hg, Fin 2 ⊕ aux_sym_6503 g d, Sum.inl, aux_sym_4509, wt, aux_sym_1698, sec, aux_sym_8720, inf, aux_sym_6531⟩, β, basis,
    aux_sym_702⟩
  have h_step_206 : ∀ o : {o // key o = (γ₀, aux_sym_5058)}, ∃ C : AuxNs3311 (s := s) γ₀ (X o.1) (e o.1),
      C.π = polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) (G o.1))) ∧
        C.a = fun k => aux_sym_5600 o.1 (first (Fin.cast h_step_44835 k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, aux_sym_3246⟩ := h_step_35130 _ (aux_sym_5600 o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : AuxNs3311 (s := s) γ' (X o) (e o),
        C.π = polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) (G o))) ∧
          C.a = fun k => aux_sym_5600 o (first (Fin.cast h_step_44835 k)) from H γ₀ (h_step_48187 o ho)
    rintro _ rfl
    refine aux_sym_2482.eq_of_poly_alg_hom_lem_2 (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) h_step_38061 (h_step_44835 ▸ aux_sym_4352)
      (hinj.comp (Fin.cast_injective h_step_44835)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := aux_sym_3246 (Fin.castAdd 2 i)
      refine ⟨Fin.cast h_step_44835.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := aux_sym_2482.aux_exists_lem_255 hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C h_step_1631 h_step_43722 using h_step_206
  obtain ⟨aux_sym_10304, -, -, h_step_4260⟩ := poly_exists_lem_11 (X := fun o : {o // key o = (γ₀, aux_sym_5058)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).toAuxStruct)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [h_step_48187 o.1 o.2] at h; exact h)
  have h_step_2180 : ∀ o : {o // key o = (γ₀, aux_sym_5058)}, G o.1 = aux_sym_10304.map (mapRingHom (AuxNs2579.aux_sym_42 o)) := fun o => by
    have h' : (X o.1).AuxNs6201 (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [h_step_48187 o.1 o.2] at h'
    exact h'.aux_lem_11925.aux_lem_392 (h_step_4260 o).aux_lem_11925
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, aux_sym_5058)} =>
      (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) (G o.1))).coeff i) ∈
        AuxNs2579 (fun o : {o // key o = (γ₀, aux_sym_5058)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert AuxNs2579.coeff_mem_lem_41 (polyDef_142 (8 * g - 8) aux_sym_10304) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [h_step_2180 o, eq_of_poly_ring_hom_lem_16]
  obtain ⟨h_step_8219, hvb⟩ := AuxNs2579.coeff_mem_of_poly_lem_5
    (fun o : {o // key o = (γ₀, aux_sym_5058)} => polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).poly_eq_lem_189 hg).1) (fun o => ((hG o.1).poly_eq_lem_189 hg).2) hBc
  let V : AuxStruct320 s d {o // key o = (γ₀, aux_sym_5058)} :=
    { aux_sym_7090 := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => aux_sym_5952 o.1
      admissible := fun o => he o.1
      aux_sym_10512 := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, aux_sym_5058)} =>
            (polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [h_step_1631 o]
        rw [h]
        exact h_step_8219 i
      aux_sym_1144 := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, aux_sym_5058)} => aux_sym_5600 o.1 (first (Fin.cast h_step_44835 k)) :=
          funext fun o => by rw [h_step_43722 o]
        rw [h]
        generalize first (Fin.cast h_step_44835 k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [aux_sym_5600] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, aux_sym_5058)} => aux_sym_5600 o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, aux_sym_5058)} => aux_sym_5600 o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [aux_sym_5600]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, aux_sym_5058)} => aux_sym_5600 o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, aux_sym_5058)} => aux_sym_5600 o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [aux_sym_5600]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl h_step_31574 _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end aux_sym_5167.aux_sym_3096
