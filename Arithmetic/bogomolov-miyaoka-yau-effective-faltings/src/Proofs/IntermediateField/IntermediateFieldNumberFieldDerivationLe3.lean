module
public import Proofs.NumberField.NumberFieldMvpolyMatrix83
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation29
public import Proofs.NumberField.NumberFieldDerivationMvpoly29
import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037 IntermediateFieldMvpolyNs6

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀)

private theorem matrix_det_le_of_derivation_lem_2 {G : ℕ → ℕ} (hint : AuxNs32.Integral G) (E : AuxNs1828)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.AuxStruct302 g c)
    (ha : E.AuxStruct302 g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (aux_sym_706 : f ≠ 0)
    (aux_sym_6395 : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (h_step_14397 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (aux_sym_2965 : aux_sym_9536 g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', aux_sym_9536 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (matrix_det_le_of_derivation_lem hint E g c a hc ha hcard D hK w s f hw hs hs0 aux_sym_706 aux_sym_6395
    (fun J => ?_) aux_sym_2965 hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert h_step_14397 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def AuxNs6080.auxDef_5128 : Unit → aux_sym_5538.Z.K := fun _ => aux_sym_5538.w aux_sym_4987.aux_sym_153

open Classical in
def AuxNs6080.aevalDef_20 (ω : AuxNs2798 ρ) (b : B) (f₀ : aux_sym_5538.Z.K) :
    Fin (r + 1) ⊕ (aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b) →
      aux_sym_5538.Z.K :=
  Sum.elim (fun l => aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b)) fun f => f / f₀

theorem AuxNs6080.alg_hom_mem_lem_3 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k aux_sym_5538.Z.K c ∈ gen aux_sym_5538.auxDef_5128 := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k aux_sym_5538.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k aux_sym_5538.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range aux_sym_5538.auxDef_5128 = {algebraMap k aux_sym_5538.Z.K θ} := by
    ext
    simp [AuxNs6080.auxDef_5128, aux_sym_5538.alg_hom_fld_21, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem AuxNs6080.alg_hom_eq_lem_324 {a : aux_sym_5538.Z.K} (ha : a ∈ gen aux_sym_5538.auxDef_5128) :
    ∃ c : k, algebraMap k aux_sym_5538.Z.K c = a := by
  have hle : gen aux_sym_5538.auxDef_5128 ≤ (algebraMap k aux_sym_5538.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [AuxNs6080.auxDef_5128, aux_sym_5538.alg_hom_fld_21]⟩
  exact hle ha

theorem AuxNs6080.aux_sym_2419 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : AuxNs2798 ρ) (b : B)
    (f₀ : aux_sym_5538.Z.K) {x : aux_sym_5538.Z.K} (hx : x ∈ aux_sym_5538.Z.aux_sym_7565 b) :
    x ∈ Algebra.adjoin (gen aux_sym_5538.auxDef_5128) (Set.range (aux_sym_5538.aevalDef_20 ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b) = aux_sym_5538.Z.ξ l / aux_sym_5538.Z.ξ b := by
      rw [eq_div_iff (aux_sym_5538.aux_ne_zero_lem_1091 b), aux_sym_5538.aux_eq_lem_3612]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [AuxNs6080.aevalDef_20, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, aux_sym_5538.alg_hom_mem_lem_3 hθ c⟩ : gen aux_sym_5538.auxDef_5128)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem AuxNs6080.submodule_eq_of_intermediate_field_lem (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : AuxNs2798 ρ)
    (b : B) (f₀ : aux_sym_5538.Z.K) {v : Fin aux_sym_5538.Z.n → aux_sym_5538.Z.K} (aux_sym_6589 : v ∈ aux_sym_5538.Z.aux_decl_46 b) :
    v ∈ Submodule.span (Algebra.adjoin (gen aux_sym_5538.auxDef_5128) (Set.range (aux_sym_5538.aevalDef_20 ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen aux_sym_5538.auxDef_5128) (Set.range (aux_sym_5538.aevalDef_20 ω b f₀)),
        y = fun i => aux_sym_5538.Z.D i u} := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, aux_sym_5538.aux_sym_2419 hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, aux_sym_5538.aux_sym_2419 hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen aux_sym_5538.auxDef_5128) (Set.range (aux_sym_5538.aevalDef_20 ω b f₀))) hx

open Classical in
theorem AuxNs6080.card_le_lem_274 (hG : aux_sym_8606 G) (hr : r + 1 ≤ aux_sym_5538.m) {ω : AuxNs2798 ρ}
    (h_step_39204 : ω.g ≤ aux_sym_5538.m) (t : aux_sym_5538.Z.K) (b : Fin (r + 1)) :
    (aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) t e b).card ≤ G^[3] aux_sym_5538.m := by
  have hn : aux_sym_5538.Z.n ≤ aux_sym_5538.m := (Nat.le_succ_of_le aux_sym_5538.aux_sym_9024).trans hr
  have h1 : ω.g ^ aux_sym_5538.Z.n ≤ G^[1] aux_sym_5538.m := hG.aux_sym_32 (i := 0) h_step_39204 hn
  have h2 : ω.g ^ aux_sym_5538.Z.n * aux_sym_5538.Z.n ≤ G^[2] aux_sym_5538.m := hG.aux_sym_351 h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.aux_sym_266 (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem AuxNs6080.aux_lem_31267 (hG : aux_sym_8606 G) (hr : r + 1 ≤ aux_sym_5538.m) :
    aux_sym_5538.auxDef_4941.AuxStruct302 (G^[5] aux_sym_5538.m) aux_sym_5538.auxDef_5128 :=
  ⟨(Nat.le_succ_of_le aux_sym_5538.card_le_lem_142).trans (hr.trans (hG.aux_sym_582 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.aux_sym_582 5 _))),
    fun _ => aux_sym_9536.mono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (aux_sym_5538.size _)⟩

open Classical in
theorem AuxNs6080.card_aeval_le_lem (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) (hr : r + 1 ≤ aux_sym_5538.m)
    {ω : AuxNs2798 ρ} {g : ℕ} (hg : g ≤ G aux_sym_5538.m) (h_step_39204 : ω.g ≤ aux_sym_5538.m)
    (hc : ∀ a b l, ∃ q, aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l)
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : aux_sym_5538.Z.K}
    (hf₀ : f₀ ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b)
    (aux_sym_706 : f₀ ≠ 0) :
    aux_sym_5538.auxDef_4941.AuxStruct302 (G^[5] aux_sym_5538.m) (aux_sym_5538.aevalDef_20 ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b)) + 1 ≤
        G^[5] aux_sym_5538.m := by
  have h_step_24143 : 1 ≤ G^[4] aux_sym_5538.m := le_trans (by omega) (hr.trans (hG.aux_sym_582 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b)) + 1 ≤
      G^[5] aux_sym_5538.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := aux_sym_5538.card_le_lem_274 hG hr h_step_39204 (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] aux_sym_5538.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : aux_sym_5538.m + 1 ≤ aux_sym_5538.m + 2).trans
        ((hG.aux_le_lem_2123 _).trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.aux_sym_266 h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.aux_sym_3857 (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le aux_sym_5538.card_le_lem_142).trans (hr.trans (hG.aux_sym_582 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact aux_sym_9536.mono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (aux_sym_5538.size _)
  · exact aux_lem_29283 h_step_53332 _ h_step_24143 (aux_sym_5538.of_aeval_lem_6 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b hf)
      (aux_sym_5538.of_aeval_lem_6 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b hf₀) aux_sym_706

open Classical in
theorem AuxNs6080.of_intermediate_field_aeval_lem (hG : aux_sym_8606 G) (h_step_53332 : AuxNs32.AuxNs263 G) (hr : r + 1 ≤ aux_sym_5538.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : AuxNs2798 ρ} {g : ℕ} (hg : g ≤ G aux_sym_5538.m)
    (h_step_39204 : ω.g ≤ aux_sym_5538.m) (hc : ∀ a b l, ∃ q, aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l)
    (hs : (aux_sym_9076 θ qs).IsHomogeneous e) (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : aux_sym_5538.Z.K}
    (hf₀ : f₀ ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b)
    (aux_sym_706 : f₀ ≠ 0) (I : Fin aux_sym_5538.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen aux_sym_5538.auxDef_5128) (Set.range (aux_sym_5538.aevalDef_20 ω b f₀)))
      ((aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I / f₀) ^ (G^[6] aux_sym_5538.m) / aux_sym_5538.w (aux_sym_4987.aux_decl_265 b)) := by
  set A := Algebra.adjoin (gen aux_sym_5538.auxDef_5128) (Set.range (aux_sym_5538.aevalDef_20 ω b f₀))
  set s := aux_sym_5538.w (aux_sym_4987.aux_decl_265 b)
  set t := aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)
  have hs0 : s ≠ 0 := aux_sym_5538.ne_zero_of_aeval_lem_5 hs aux_sym_2965 hB b
  have hsub : ∀ f ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have h_step_19501 : ∀ I, aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] aux_sym_5538.m, IsIntegral A ((aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] aux_sym_5538.m = (G^[6] aux_sym_5538.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (h_step_19501 I)⟩)).pow _).mul hint
  by_cases hn : aux_sym_5538.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (aux_sym_5538.Z.aux_lem_19373 hn _).isIntegral.tower_top⟩
  have h_step_21979 : aux_sym_5538.m ≤ G^[5] aux_sym_5538.m := hG.aux_sym_582 5 _
  have h_step_24143 : 1 ≤ G^[4] aux_sym_5538.m := le_trans (by omega) (hr.trans (hG.aux_sym_582 4 _))
  have hsize := fun {f} (hf : f ∈ aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) t e b) =>
    aux_sym_5538.of_aeval_lem_6 hG h_step_53332 hr hg hc hs aux_sym_2965 hB b hf
  obtain ⟨h_step_32381, hcard⟩ := aux_sym_5538.card_aeval_le_lem hG h_step_53332 hr hg h_step_39204 hc hs aux_sym_2965 hB b hf₀ aux_sym_706
  have h_step_3037 := aux_sym_5538.aux_lem_31267 hG hr
  have hK : ∀ x : aux_sym_5538.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := aux_sym_5538.Z.aux_eq_lem_10669 b (aux_sym_5538.aux_ne_zero_lem_1091 b) x
    exact ⟨p, aux_sym_5538.aux_sym_2419 hθ ω b f₀ hp, q, aux_sym_5538.aux_sym_2419 hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, numberFieldMvpolyDef_13 aux_sym_5538.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => aux_sym_5538.Z.D i u} :=
    fun j => aux_sym_5538.submodule_eq_of_intermediate_field_lem hθ ω b f₀
      ((aux_lem_22285 k r ι ρ deg hρ ω aux_sym_5538.Z aux_sym_5538.eqns).1 j b (aux_sym_5538.aux_ne_zero_lem_1091 b))
  have hsA : s ∈ A := by
    have h := aux_sym_5538.Z.aeval_eq_of_mvpoly_lem_33 _ hs b (aux_sym_5538.aux_ne_zero_lem_1091 b)
    rw [← aux_sym_5538.aeval_eq_lem_50 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (aux_sym_5538.aux_ne_zero_lem_1091 b))] at h
    exact aux_sym_5538.aux_sym_2419 hθ ω b f₀ h.2
  have h_step_14397 : ∀ (J : Fin aux_sym_5538.Z.n → Fin ω.g) (i₀ : Fin aux_sym_5538.Z.n),
      (Matrix.updateRow (Matrix.of fun i => numberFieldMvpolyDef_13 aux_sym_5538.Z ω (J i)) i₀
        fun i => aux_sym_5538.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => aux_sym_5538.Z.D i s / s) = aux_sym_5538.Z.auxDef_5511 t e b :=
      funext fun i => (aux_sym_5538.aeval_lem_25 b i).symm
    have hm : aux_sym_5538.Z.matrixDetDef_38 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aux_sym_5538.Z.auxDef_5511 t e b) J i₀ ∈
        aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have h_step_49169 : aux_sym_9536 (G^[5] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y s⁻¹ :=
    aux_sym_9536.mono (hG.aux_sym_3857 (i := 2) (j := 5) (by norm_num) le_rfl)
      (h_step_53332.aux_sym_5779.aux_decl_130 (aux_sym_5538.size _))
  have hyz : ∀ I, aux_sym_9536 (G^[5] aux_sym_5538.m) aux_sym_5538.auxDef_4941.y (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I = 0
    · rw [h0, div_zero]
      exact aux_sym_9536.mono (le_trans (by omega : 2 ≤ aux_sym_5538.m + 2) ((hG.aux_le_lem_2123 _).trans
        (hG.aux_sym_3857 (i := 1) (j := 5) (by norm_num) le_rfl)))
        (aux_lem_20994 _ (Or.inl rfl))
    · exact aux_lem_29283 h_step_53332 _ h_step_24143 (hsize hf₀) (hsize (h_step_19501 I)) h0
  obtain ⟨N, hN, hint⟩ := matrix_det_le_of_derivation_lem_2 h_step_53332.aux_decl_440 aux_sym_5538.auxDef_4941
    (G^[5] aux_sym_5538.m) aux_sym_5538.auxDef_5128 (aux_sym_5538.aevalDef_20 ω b f₀) h_step_3037 h_step_32381 hcard (Nat.pos_of_ne_zero hn)
    aux_sym_5538.Z.D hK (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) s f₀ hw hsA hs0 aux_sym_706 (fun I => hsub _ (h_step_19501 I)) h_step_14397 h_step_49169
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end aux_sym_7037

end AuxNs3019.AuxNs4389
