import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff
import Proofs.Valuation.ValuationMatrixDetEq4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3227

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
  {t : Ω} {X : Frame Ω F} {b : aux_sym_3292 L t} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}

theorem aux_sym_9741 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.aux_sym_10325} {x : aux_sym_9762 Ω F} (hx : M.Over x β) : x.aux_decl_218 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.fld_2117 L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.aux_sym_5632.aux_sym_3971 Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.aux_iff_lem_967 h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.aux_iff_lem_967 hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem aux_lem_8092 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : aux_sym_5384 X 2 b.1 q ≤ 1) (β : S.aux_sym_10325) : q * M.gen X β ^ 2 ∈ M.AuxStruct4 β := by
  have hc := (k.form.aux_sym_5384 L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.fld_2117 L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => aux_sym_9741 k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.aux_sym_4658 X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.aux_sym_4658 X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem aux_mem_lem_2734 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (β : S.aux_sym_10325) : (1 : F) ∈ M.AuxStruct4 β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.aux_sym_1816 k.aux_sym_5632.fld_124 (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem aux_mem_lem_1176 (k : aux_sym_5167.AuxNs6225.AuxStruct41) {β : S.aux_sym_10325} {a a' : F} (ha : a ∈ M.AuxStruct4 β) (ha' : a' ∈ M.AuxStruct4 β) :
    a - a' ∈ M.AuxStruct4 β :=
  ⟨fun x hx => x.aux_sym_3675 k.aux_sym_5632.aux_sym_7194 k.aux_sym_5632.aux_sym_3120 (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [AuxNs699 Ω F] in
theorem aux_le_lem_4779 (hM : AuxNs6188 X b.1 M) {β : S.aux_sym_10325} {a : F} (ha : a ∈ M.AuxStruct4 β) {x : aux_sym_9762 Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.alg_hom_le_lem _))

theorem sum_lem_4 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M) {β : S.aux_sym_10325} {x : aux_sym_9762 Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.aux_iff_lem_8 k.aux_sym_5632 (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.aux_lem_530 k.aux_sym_5632.aux_sym_7194 k.aux_sym_5632.aux_sym_3120 k.aux_sym_5632.fld_124 k.aux_sym_5632.aux_sym_7926
        (aux_sym_9741 k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (aux_sym_9741 k hB hM hs hx), ih, smul_mul_assoc,
      x.aux_lem_119 k.aux_sym_5632 _ (aux_sym_9741 k hB hM (hq j) hx)]

theorem aux_sym_5846 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M) {P : Finset S.aux_sym_10325}
    (hP : aux_sym_5167.AuxNs6225.AuxStruct266 X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    AuxNs6291.AuxNs420 b.1 (aux_sym_5384 X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.aux_sym_5632.fld_2430 L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (aux_sym_9762 L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, aux_sym_1515⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.fld_2117 L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.aux_sym_4658 X 3 i₀ s₃ = 0 := by simp [AuxStruct121.aux_sym_4658, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply aux_sym_1515
    rw [hg, (hM.aux_sym_2057 _ 0 (by simp)).2 (by simp)]
    exact (P₀.aux_iff_lem_8 k.aux_sym_5632 (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.aux_sym_5384 L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [AuxStruct121.aux_sym_4658, div_eq_mul_inv]

theorem aux_lem_351 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M)
    (h_step_6662 : AuxNs6291.AuxNs420 b.1 (aux_sym_5384 X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.aux_sym_10325}
    {x : aux_sym_9762 Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ aux_sym_5384 X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := h_step_6662
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 q (hs ▸ hq)
  rw [sum_lem_4 k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact aux_le_lem_4779 hM (aux_lem_8092 k hB hM (hfR i) (hf.apply i).le β) hx

theorem aux_le_lem_115 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M)
    (h_step_6662 : AuxNs6291.AuxNs420 b.1 (aux_sym_5384 X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.aux_sym_10325}
    {x x' : aux_sym_9762 Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ aux_sym_5384 X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (aux_lem_351 k hB hM h_step_6662 hq hx) (aux_lem_351 k hB hM h_step_6662 hq hx'))

theorem aux_decl_391 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hB : AuxNs311 L t) (hM : AuxNs6188 X b.1 M) {P : Finset S.aux_sym_10325}
    (hP : aux_sym_5167.AuxNs6225.AuxStruct266 X b.1 M P) : ∀ β ∈ P, S.aux_sym_2786 β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, aux_sym_6589⟩ := hP.free β hβ
  have aux_sym_10268 : β ∈ S.aux_decl_114 := hP.sub hβ
  have aux_sym_8036 : S.aux_sym_2786 β ≠ β := by
    unfold AuxNs5357.aux_decl_114 at aux_sym_10268
    exact (Set.Finite.mem_toFinset _).1 aux_sym_10268
  have h1 := aux_sym_6589 β hβ
  have h2 := aux_sym_6589 (S.aux_sym_2786 β) hβ'
  simp only [↓reduceIte] at h1
  simp only [aux_sym_8036, ↓reduceIte] at h2
  rw [(k.model.fld_450 L Ω F t hB X b S M hM.pre β aux_sym_10268).1, neg_sq] at h2
  have h3 := hM.eq_of_valuation_alg_hom_lem_11 b.2.1 (aux_lem_8092 k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem finrank_lt_lem_2 (k : aux_sym_5167.AuxNs6225.AuxStruct41) (hg : 2 ≤ aux_sym_2928 Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : AuxNs84 Ω F).aux_sym_377 = 0 := by simp [AuxNs84.aux_sym_377]
  have hK := k.aux_sym_5632.fld_1093 Ω F X
  have hd := k.aux_sym_5632.fld_1690 Ω F ((2 : ℤ) • X.K + 0) (by
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hK, h0]
    have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hK, h0] at hR
  have : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3227
