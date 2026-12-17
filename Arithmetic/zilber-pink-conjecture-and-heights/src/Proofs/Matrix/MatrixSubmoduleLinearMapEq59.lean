import Proofs.Convex.ConvexMatrixDetDefs2
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolySubgroupComplexIff

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxStruct23
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_sym_280)
open aux_sym_9078.F (aux_decl_279)

variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ s : aux_sym_3583 n ℂ} {Γ Λ : Subgroup (aux_sym_5527 n)} {γ : aux_sym_5527 n} {W : Set (aux_sym_3583 n ℂ)} {U : aux_sym_5898 n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : MatrixSumStruct n} {g : aux_sym_5046 n R}
theorem aux_eq_lem_10227 (x : aux_sym_3583 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_1058 (g : aux_sym_5046 n R) (x : aux_sym_3583 n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem aux_lem_14785 (i : Function.Injective φ) (h : aux_sym_10576 L (g.map φ)) : aux_sym_10576 L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_1058]; exact h _)
theorem aux_lem_17201 (h : aux_sym_10576 L g) : aux_sym_10576 L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ aux_sym_5248 L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ aux_sym_5248 L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_1058] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev aux_sym_5908 : Prop := auxDef_4889 D μ₀ (aux_sym_7426 ℝ γ)
def ac (γ : aux_sym_5527 n) (μ : aux_sym_3583 n ℂ) : aux_sym_3583 n ℂ := aux_sym_7426 ℂ γ *ᵥ μ
theorem complex_eq_lem_336 (γ : aux_sym_5527 n) : (aux_sym_7426 ℝ γ).map ofReal = aux_sym_7426 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem aux_eq_lem_7710 (γ δ : aux_sym_5527 n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, aux_eq_lem_4990, ← mulVec_mulVec]; rfl
theorem aux_eq_lem_2585 (μ : aux_sym_3583 n ℂ) : ac 1 μ = μ := by rw [ac, aux_eq_lem_9070, one_mulVec]
theorem aux_eq_lem_16411 (γ : aux_sym_5527 n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← aux_eq_lem_7710, inv_mul_cancel, aux_eq_lem_2585]
theorem complex_eq_lem_35 (x y : aux_sym_3583 n ℚ) : ad D.L ℂ (aux_decl_221 ℂ x) *ᵥ aux_decl_221 ℂ y = aux_decl_221 ℂ (ad D.L ℚ x *ᵥ y) :=
  ((aux_eq_lem_1058 (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (aux_eq_lem_10227 _ x))).symm
theorem complex_eq_lem_68 (x : aux_sym_3583 n ℚ) : aux_sym_7426 ℂ γ *ᵥ aux_decl_221 ℂ x = aux_decl_221 ℂ (aux_sym_7426 ℚ γ *ᵥ x) :=
  ((aux_eq_lem_1058 (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem complex_mem_lem_27 (u : s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))) : s ∈ aux_sym_8744 D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (aux_decl_221 ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (complex_eq_lem_35 D.w x).trans ((congrArg (aux_decl_221 ℂ) (D.low m)).trans (funext fun i => by simp [aux_decl_221]))) u :)
namespace aux_sym_5908
variable (h : aux_sym_5908 D μ₀ γ)
include h
theorem aux_sym_41 (R : Type) [CommRing R] : aux_sym_10576 D.L (aux_sym_7426 R γ) := aux_lem_17201 (Int.castRingHom R) (aux_lem_14785 (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem aux_sym_4418 : ac γ '' aux_sym_94 D μ₀ = aux_sym_94 D μ₀ := by have := h.2.2.2; rwa [complex_eq_lem_336] at this
theorem aux_sym_208 (u : μ ∈ aux_sym_94 D μ₀) : ac γ μ ∈ aux_sym_94 D μ₀ := h.aux_sym_4418.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ aux_sym_94 D μ₀) : ac γ⁻¹ μ ∈ aux_sym_94 D μ₀ := by obtain ⟨x, v, rfl⟩ := h.aux_sym_4418.ge u; rwa [aux_eq_lem_16411]
theorem aux_sym_35 (u : s ∈ aux_sym_8744 D.L D.w ℂ 2) : aux_sym_7426 ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : aux_sym_5046 n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (aux_sym_7426 ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← complex_eq_lem_336, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← complex_eq_lem_106, show aux_sym_135 (aux_decl_221 ℝ D.w) = aux_decl_221 ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem aux_sym_344 (u : s ∈ aux_sym_8744 D.L D.w ℂ 2) : aux_sym_7426 ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * aux_sym_7426 ℂ γ := by
  rw [mul_add, add_mul, h.aux_sym_41 ℂ s, h.aux_sym_35 u, mul_one, one_mul]
theorem aux_sym_53 {B} (f : AuxNs564 D μ₀ μ B) : AuxNs564 D μ₀ (ac γ⁻¹ μ) ((aux_sym_7426 ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((aux_sym_7426 ℂ γ)ᵀ * of B) = -((aux_sym_7426 ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.aux_sym_41 ℂ, show aux_sym_7426 ℂ γ *ᵥ _ = μ from aux_eq_lem_16411 γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (aux_sym_7426 ℂ γ) ▸ isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1)).trans f.2.2⟩
theorem aux_sym_4531 (m : ∀ a, auxDef_4889 D μ₀ a → auxDef_4889 D μ₀ (a * aux_sym_7426 ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ aux_sym_4531 D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ AuxNs1671.aux_sym_4531 D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : aux_sym_5046 n ℂ) (B : aux_sym_2504 D μ₀), (aux_sym_7426 ℂ γ)ᵀ * of (gᵀ * of B :) = (g * aux_sym_7426 ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((aux_sym_7426 ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.aux_sym_53 v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (aux_sym_3558 D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.aux_sym_53 v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.aux_sym_53 v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.aux_sym_53 v))
    rw [← aux_eq_lem_4990, show t * γ = γ * (γ⁻¹ * t * γ) by group, aux_eq_lem_4990, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.aux_sym_53 v))
    rw [← h.aux_sym_344 u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * aux_sym_7426 ℝ γ).map ofReal = b.map ofReal * (aux_sym_7426 ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), complex_eq_lem_336, ← e] at this
end aux_sym_5908
theorem aux_lem_17585 {ι : Type} {k χ} (t : Finset ι) {f : ι → aux_sym_2504 D μ₀ → ℂ} (h : ∀ i ∈ t, AuxNs2025 D μ₀ Γ k χ (f i)) :
    AuxNs2025 D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem aux_mem_lem_708 {F F'} (u : F ∈ aux_sym_4531 D μ₀ Γ) (u' : F' ∈ aux_sym_4531 D μ₀ Γ) : F * F' ∈ aux_sym_4531 D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨aux_lem_17585 _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show aux_decl_221 ℂ (p.1 + p.2) = aux_decl_221 ℂ p.1 + aux_decl_221 ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, aux_sym_2832.aux_sym_2758, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def aux_sym_744 : Prop := ∀ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem aux_decl_23 (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [aux_eq_zero_lem_1359, add_zero, mul_one]; rfl⟩
theorem aux_sym_1001 (μ) : Eqv D Γ μ μ := by have := aux_decl_23 (D := D) Γ.one_mem μ; rwa [aux_eq_lem_2585] at this
theorem aux_subset_lem_202 : W ⊆ aux_decl_279 ac Γ W := fun x m => ⟨1, one_mem _, x, m, (aux_eq_lem_2585 x).symm⟩
theorem aux_eq_lem_9818 (h : aux_sym_744 D W) : aux_sym_2832.aux_decl_443 (Eqv D Γ) W = aux_decl_279 ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ aux_decl_23 c x⟩⟩
theorem aux_lem_728 (h : aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W) : aux_sym_744 D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from aux_eq_lem_9070, one_mul]⟩
theorem aux_sym_4919 : aux_decl_279 (fun γ : Γ => ac γ.1) ⊤ W = aux_decl_279 ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem aux_eq_lem_3367 (l : Λ ≤ Γ) : aux_decl_279 ac Γ (aux_decl_279 ac Λ W) = aux_decl_279 ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (aux_eq_lem_7710 _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, aux_subset_lem_202 m, e⟩
variable (D U) in
def AuxNs2662 : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem aux_eq_lem_7843 (h : aux_sym_5908 D μ₀ γ) (u : AuxNs2662 D U) : ∃ U', AuxNs2662 D U' ∧ ac γ '' aux_sym_108 D μ₀ U = aux_sym_108 D μ₀ U' := by
  have e : aux_sym_2832.submoduleDef_84 ℂ (U.map (aux_sym_7426 ℚ γ).mulVecLin : Set (aux_sym_3583 n ℚ)) = (aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ))).map (aux_sym_7426 ℂ γ).mulVecLin := by
    rw [aux_sym_2832.submoduleDef_84, aux_sym_2832.submoduleDef_84, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (complex_eq_lem_68 x).symm)
  refine ⟨U.map (aux_sym_7426 ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((complex_eq_lem_68 x).symm.trans (h.aux_sym_35 (complex_mem_lem_27 (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.aux_sym_41 ℚ).aux_sym_1028 x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.aux_sym_208 m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨aux_eq_lem_16411 γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem aux_sym_4293 : Countable (aux_sym_5898 n) := Function.Surjective.countable
  (f := fun s : Finset (aux_sym_3583 n ℚ) => Submodule.span ℚ (s : Set (aux_sym_3583 n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : auxDef_11238) (aux_sym_6886 : auxDef_8653) (p : μ₀ ∈ aux_sym_8060 D)
include aut p
theorem aux_lem_22728 (u : AuxNs2662 D U) : aux_sym_744 D (aux_sym_108 D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (complex_mem_lem_27 c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (aux_decl_221 ℂ y) ∘ₗ aux_sym_5248 D.L ℂ)
    (aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (complex_eq_lem_35 z y).symm⟩⟩
theorem aux_iff_lem_637 {S} : AuxNs5216 D μ₀ Γ S ↔ ∃ U, AuxNs2662 D U ∧ (aux_sym_108 D μ₀ U).Nonempty ∧ S = aux_decl_279 ac Γ (aux_sym_108 D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [aux_eq_lem_9818 (aux_lem_22728 aut p u)])
include aux_sym_6886
theorem AuxNs334 (a : AuxNs326 D μ₀ Γ) (b : AuxNs326 D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, aux_sym_5908 D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    aux_sym_280 (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Λ) (aux_sym_4531 D μ₀ Γ) := by
  classical
  have cl := (aux_sym_6886 _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨aux_eq_lem_2585 x, fun γ _ => ⟨aux_sym_5908.aux_sym_208 (a.1 _ γ.2) u, fun δ _ => aux_eq_lem_7710 _ _ x⟩⟩, ?_, aux_sym_9434.2 ⟨empty_subset _, fun x u _ =>
    ((aux_sym_6886 _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      aux_sym_9434.2 ⟨union_subset (aux_sym_9434.1 y).1 (aux_sym_9434.1 z).1, fun x u n =>
        let ⟨_, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, aux_sym_10146⟩ := (aux_sym_9434.1 z).2 x u fun v => n (.inr v)
        ⟨_, aux_mem_lem_708 aux_sym_8407 c1, mul_ne_zero aux_sym_6691 c2, fun σ v => mul_eq_zero.2 (v.imp (aux_sym_5404 σ) (aux_sym_10146 σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, aux_decl_23 c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : aux_sym_5908 D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := aux_sym_9434.1 h
    refine aux_sym_9434.2 ⟨forall_mem_image.2 fun x u => g.aux_sym_208 (h1 u), fun x u n => ?_⟩
    obtain ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, aux_eq_lem_16411 γ.1⁻¹ x⟩
    exact ⟨_, g.aux_sym_4531 (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) aux_sym_8407, aux_sym_6691, forall_mem_image.2 fun y v =>
      (congrArg f (aux_eq_lem_16411 _ y)).trans (aux_sym_5404 y v)⟩
  · rw [(aux_sym_6886 _ D μ₀ p Γ a).1, cl, aux_sym_4919, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (aux_eq_lem_9818 (aux_lem_728 e.1)).trans e.2⟩
    have u := aux_lem_728 e
    rw [aux_eq_lem_9818 u] at e ⊢
    exact ⟨Subset.antisymm (aux_subset_lem_202.trans ((aux_eq_lem_3367 l).trans e).le) aux_subset_lem_202, e⟩
theorem fin (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6544 : aux_sym_9078.F.AuxNs197) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) (sp : auxDef_14252) {Γ₀ N} (a₀ : AuxNs326 D μ₀ Γ₀) (a : AuxNs326 D μ₀ Γ)
    (n0 : aux_sym_9078.F.AuxStruct322 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀)) (aux_sym_6713 : AuxNs383.aux_sym_5238.AuxStruct27 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀))
    (o : aux_sym_9078.F.auxDef_7149 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) (AuxNs5216 D μ₀ Γ₀))
    (d : IsGreatest (aux_sym_9078.F.aux_decl_20 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) (aux_sym_94 D μ₀)) N) :
    aux_sym_2832.AuxNs6434 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) (AuxNs5216 D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := AuxNs334 aut aux_sym_6886 p a₀ b (l.trans inf_le_right) nm
  have c' := AuxNs334 aut aux_sym_6886 p a b (l.trans inf_le_left) nm
  have no := c.aux_sym_3806 n0.wf n0.bdd
  have mv : ∀ {G}, AuxNs326 D μ₀ G → ∀ S, AuxNs5216 D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), AuxNs5216 D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (aux_iff_lem_637 aut p).1 h
    obtain ⟨U', u', e⟩ := aux_eq_lem_7843 (g.1 _ γ.2) u
    refine (aux_iff_lem_637 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [aux_eq_lem_7710, aux_eq_lem_16411, aux_eq_lem_7710]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← aux_eq_lem_7710]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', AuxNs5216 D μ₀ G S' ↔ ∃ S, AuxNs5216 D μ₀ Λ S ∧ S' = aux_decl_279 (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [aux_iff_lem_637 aut p, aux_sym_4919]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (aux_eq_lem_3367 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, aux_eq_lem_3367 l]⟩⟩
  have := aux_sym_4293 (n := n)
  have aux_sym_7098 := AuxNs383.aux_sym_5238.aux_sym_218 (c.gen n1 no aux_sym_6713) ((countable_range fun U => aux_sym_2832.aux_decl_443 (Eqv D Λ) (aux_sym_108 D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | AuxNs2662 D U ∧ x ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ))}
    have m : x ∈ aux_sym_108 D μ₀ (sInf 𝒰) := ⟨u, aux_sym_4674.2 fun φ => Submodule.mem_sInf.2 fun U h => aux_sym_4674.1 h.2 φ⟩
    refine ⟨_, ⟨(aux_iff_lem_637 aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, aux_subset_lem_202 m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (aux_iff_lem_637 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := aux_eq_lem_7843 (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (aux_eq_lem_7710 _ _ z).symm⟩
  obtain ⟨aux_sym_1323, -, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_7971 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (AuxNs5216 D μ₀ Γ) no c'.act c'.aux_sym_6762 c'.cl (mv a)
    (up (l.trans inf_le_left)) aux_sym_7098
  have op := aux_sym_4065 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) aux_sym_7098 o)
  have hl := fun W h => (((aux_sym_6886 _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) Y → x ∈ Y → aux_sym_2832.aux_decl_443 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [AuxNs383.aux_sym_5238.aux_eq_lem_3999 c.cl n1 no c.act c.aux_sym_6762 (AuxNs383.aux_sym_5238.aux_subset_lem_46 c.act subset_rfl), ← aux_sym_4257] at d
  refine ⟨⟨fun x u => ⟨aux_sym_9434.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, aux_decl_23 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, aux_sym_1001 x⟩).imp (k y) (k z)⟩, hl, aux_sym_9620.1, d, aux_sym_9620.2⟩, op, aux_sym_6544 _ _ _ _ aux_sym_1323 aux_sym_9620 op⟩
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := (aux_sym_6886 _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ aux_sym_2616 x rfl⟩ m).2 F rfl⟩

end AuxNs1671.AuxStruct23
