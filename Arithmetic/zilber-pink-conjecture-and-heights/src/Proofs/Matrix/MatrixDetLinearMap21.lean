import Proofs.MvPolynomial.MvpolyMatrixDetEq74
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6279
open Matrix aux_sym_6671.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def aux_sym_6869 : (aux_sym_5046 n R × aux_sym_5046 n' R) →ₐ[R] aux_sym_5046 m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def aux_sym_5035 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem aux_eq_lem_16168 (p : aux_sym_5046 n R × aux_sym_5046 n' R) : aux_sym_6869 R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem aux_sym_10721 (p : aux_sym_5046 n R × aux_sym_5046 n' R) (a b) : aux_sym_6869 R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [aux_eq_lem_16168, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem aux_eq_lem_15578 (a) : aux_sym_5035 e x x' (e a) = Sum.elim x x' a := by simp only [aux_sym_5035, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem aux_eq_lem_13111 {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem aux_eq_lem_4363 : (fun i => aux_sym_5035 e x x' (e (.inl i))) = x := funext fun _ => aux_eq_lem_15578 _ _ _
theorem aux_eq_lem_14707 : (fun i => aux_sym_5035 e x x' (e (.inr i))) = x' := funext fun _ => aux_eq_lem_15578 _ _ _
variable (e) in
theorem aux_sym_1815 (u : Fin m → α) : ∃ x x', u = aux_sym_5035 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), aux_eq_lem_13111 e (fun _ => by rw [aux_eq_lem_15578]; rfl) fun _ => by rw [aux_eq_lem_15578]; rfl⟩
theorem aux_iff_lem_1301 : aux_sym_5035 e x x' = aux_sym_5035 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← aux_eq_lem_4363 (e := e) x x', h, aux_eq_lem_4363], by rw [← aux_eq_lem_14707 (e := e) x x', h, aux_eq_lem_14707]⟩, fun h => by rw [h.1, h.2]⟩
theorem aux_eq_lem_10637 (f : α → β) : (fun i => f (aux_sym_5035 e x x' i)) = aux_sym_5035 e (fun i => f (x i)) fun i => f (x' i) :=
  aux_eq_lem_13111 e (fun _ => by simp only [aux_eq_lem_15578, Sum.elim_inl]) fun _ => by simp only [aux_eq_lem_15578, Sum.elim_inr]
end
variable (e R) in
def linearMapDef_122 : (aux_sym_3583 n R × aux_sym_3583 n' R) →ₗ[R] aux_sym_3583 m R where
  toFun p := aux_sym_5035 e p.1 p.2
  map_add' _ _ := aux_eq_lem_13111 e (fun _ => by simp only [Pi.add_apply, aux_eq_lem_15578]; rfl) fun _ => by simp only [Pi.add_apply, aux_eq_lem_15578]; rfl
  map_smul' c p := (aux_eq_lem_10637 p.1 p.2 (c • ·)).symm
section
variable (x y : aux_sym_3583 n R) (x' y' : aux_sym_3583 n' R) (p : aux_sym_5046 n R × aux_sym_5046 n' R)
theorem aux_eq_zero_lem_1992 : aux_sym_5035 e (0 : aux_sym_3583 n R) (0 : aux_sym_3583 n' R) = 0 := (linearMapDef_122 R e).map_zero
theorem aux_eq_lem_7112 : aux_sym_5035 e x x' + aux_sym_5035 e y y' = aux_sym_5035 e (x + y) (x' + y') := ((linearMapDef_122 R e).map_add (x, x') (y, y')).symm
theorem aux_eq_lem_2964 : aux_sym_5035 e x x' - aux_sym_5035 e y y' = aux_sym_5035 e (x - y) (x' - y') := ((linearMapDef_122 R e).map_sub (x, x') (y, y')).symm
theorem aux_eq_lem_10558 (c : R) : c • aux_sym_5035 e x x' = aux_sym_5035 e (c • x) (c • x') := ((linearMapDef_122 R e).map_smul c (x, x')).symm
theorem aux_eq_lem_2886 : aux_sym_6869 R e p *ᵥ aux_sym_5035 e x x' = aux_sym_5035 e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine aux_eq_lem_13111 e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, aux_eq_lem_15578, aux_sym_10721, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem aux_injective_lem_315 : Function.Injective (aux_sym_6869 R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem det_eq_lem_39 : (aux_sym_6869 R e p).det = p.1.det * p.2.det := by rw [aux_eq_lem_16168, det_reindex_self, det_fromBlocks_zero₂₁]
theorem aux_eq_lem_7659 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (aux_sym_6869 R e p).map f = aux_sym_6869 S e (p.1.map f, p.2.map f) := by
  rw [aux_eq_lem_16168, aux_eq_lem_16168, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem aux_eq_lem_2076 {g : aux_sym_5046 m R} (h : g * aux_sym_6869 R e (1, 0) = aux_sym_6869 R e (1, 0) * g) : ∃ p, g = aux_sym_6869 R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem aux_eq_lem_9207 {A : aux_sym_5046 n ℂ} {B : aux_sym_5046 n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (aux_sym_6869 ℂ e (A, B))⁻¹ = aux_sym_6869 ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (aux_sym_6869 ℂ e))
theorem aux_eq_lem_7802 (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : aux_sym_135 (aux_sym_5035 e x x') = aux_sym_5035 e (aux_sym_135 x) (aux_sym_135 x') := aux_eq_lem_10637 x x' fun t : ℝ => (t : ℂ)
theorem aux_eq_lem_13913 (x : aux_sym_3583 n ℚ) (x' : aux_sym_3583 n' ℚ) : aux_sym_8218 (aux_sym_5035 e x x') = aux_sym_5035 e (aux_sym_8218 x) (aux_sym_8218 x') := aux_eq_lem_10637 x x' fun t : ℚ => (t : ℝ)
theorem aux_eq_lem_15698 (x : aux_sym_3583 n ℤ) (x' : aux_sym_3583 n' ℤ) : aux_sym_7755 (aux_sym_5035 e x x') = aux_sym_5035 e (aux_sym_7755 x) (aux_sym_7755 x') := aux_eq_lem_10637 x x' fun t : ℤ => (t : ℚ)
theorem aux_iff_lem_862 (M : ℕ) (p q : aux_sym_5046 n ℤ × aux_sym_5046 n' ℤ) : aux_sym_2711 M (aux_sym_6869 ℤ e p) (aux_sym_6869 ℤ e q) ↔ aux_sym_2711 M p.1 q.1 ∧ aux_sym_2711 M p.2 q.2 := by
  simp only [aux_sym_2711, ← map_sub, e.surjective.forall, aux_sym_10721, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def aux_sym_352 (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') : aux_sym_5527 m := ⟨aux_sym_6869 ℤ e (γ.1, δ.1), aux_sym_6869 ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (aux_sym_6869 ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (aux_sym_6869 ℤ e)⟩
theorem aux_lem_32126 (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') : (aux_sym_352 e γ δ).1.map (Int.cast : ℤ → R) =
    aux_sym_6869 R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := aux_eq_lem_7659 _ _ Int.cast_zero
theorem aux_eq_lem_1239 (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : aux_sym_47 (aux_sym_352 e γ δ) (aux_sym_5035 e x x') = aux_sym_5035 e (aux_sym_47 γ x) (aux_sym_47 δ x') := by
  rw [aux_sym_47, aux_lem_32126, aux_eq_lem_2886]; rfl
theorem aux_iff_lem_1361 (M : ℕ) (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') : aux_sym_2711 M (aux_sym_352 e γ δ).1 1 ↔ aux_sym_2711 M γ.1 1 ∧ aux_sym_2711 M δ.1 1 := by
  rw [← map_one (aux_sym_6869 ℤ e)]; exact aux_iff_lem_862 M _ _
theorem norm_le_lem_144 (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : 1 + ‖aux_sym_5035 e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖aux_sym_5035 e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [aux_eq_lem_15578]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [aux_eq_lem_15578]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem complex_deriv_lem_37 : Differentiable ℂ fun p : aux_sym_3583 n ℂ × aux_sym_3583 n' ℂ => aux_sym_5035 e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (linearMapDef_122 ℂ e)).differentiable

end aux_sym_6671.aux_sym_2902.aux_sym_6279
namespace aux_sym_6671.aux_sym_2902.aux_sym_6279
open Matrix aux_sym_6671.L
open aux_sym_6671.aux_sym_4804 (aux_sym_4150)
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem aux_lem_780 {α : Type} (x : aux_sym_3583 D.n α) (x' : aux_sym_3583 D'.n α) : aux_sym_297 e x x' = aux_sym_5035 e x x' := rfl
theorem aux_eq_lem_1738 (A : aux_sym_5046 D.n R) (B : aux_sym_5046 D'.n R) : aux_sym_3452 e A B = aux_sym_6869 R e (A, B) := rfl
variable (h : auxDef_688 e)
include h
theorem aux_eq_lem_1883 (x : aux_sym_3583 D.n R) (x' : aux_sym_3583 D'.n R) : ad E.L R (aux_sym_5035 e x x') = aux_sym_6869 R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem aux_eq_lem_15649 (x y : aux_sym_3583 D.n R) (x' y' : aux_sym_3583 D'.n R) :
    ad E.L R (aux_sym_5035 e x x') *ᵥ aux_sym_5035 e y y' = aux_sym_5035 e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [aux_eq_lem_1883 h, aux_eq_lem_2886]
theorem aux_iff_lem_1557 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : aux_sym_5035 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem aux_eq_lem_15168 : E.y₀ = aux_sym_5035 e D.y₀ D'.y₀ := h.2.2
theorem aux_iff_lem_1739 (γ : aux_sym_5527 D.n) (δ : aux_sym_5527 D'.n) :
    auxDef_4889 E.L E.y₀ (aux_sym_352 e γ δ) ↔ auxDef_4889 D.L D.y₀ γ ∧ auxDef_4889 D'.L D'.y₀ δ := by
  have k : ∀ a b, aux_sym_6869 ℤ e (γ.1, δ.1) * ad E.L ℤ (aux_sym_5035 e a b) = ad E.L ℤ (aux_sym_6869 ℤ e (γ.1, δ.1) *ᵥ aux_sym_5035 e a b) * aux_sym_6869 ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [aux_eq_lem_2886, aux_eq_lem_1883 h, aux_eq_lem_1883 h, ← map_mul, ← map_mul, aux_injective_lem_315.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, aux_sym_5035 e a b ∈ aux_sym_47 (aux_sym_352 e γ δ) '' E.X ↔ a ∈ aux_sym_47 γ '' D.X ∧ b ∈ aux_sym_47 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := aux_sym_1815 e u
      rw [aux_eq_lem_1239, aux_iff_lem_1301] at q
      exact ⟨⟨v, ((aux_iff_lem_1557 h v w).1 hu).1, q.1⟩, w, ((aux_iff_lem_1557 h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, aux_sym_6589, rfl⟩, w, hw, rfl⟩
      exact ⟨aux_sym_5035 e v w, (aux_iff_lem_1557 h v w).2 ⟨aux_sym_6589, hw⟩, aux_eq_lem_1239 γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (aux_iff_lem_1557 h a b)
    have aux_sym_3336 := (j _ _).2 ⟨aux_sym_4150 D, aux_sym_4150 D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, aux_sym_3336.2⟩).1, fun s => ((j a _).2 ⟨s, aux_sym_4150 D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨aux_sym_3336.1, s⟩).2, fun s => ((j _ b).2 ⟨aux_sym_4150 D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := aux_sym_1815 e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := aux_sym_1815 e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (aux_iff_lem_1557 h a b).symm
theorem aux_iff_lem_81 (lv : F.aux_sym_3085) {M : ℕ} (h3 : 3 ∣ M) (γ : aux_sym_5527 E.n) :
    γ ∈ E.aux_sym_5807 M ↔ ∃ α ∈ D.aux_sym_5807 M, ∃ β ∈ D'.aux_sym_5807 M, γ = aux_sym_352 e α β := by
  have k : ∀ α β, aux_sym_352 e α β ∈ E.aux_sym_5807 M ↔ α ∈ D.aux_sym_5807 M ∧ β ∈ D'.aux_sym_5807 M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (aux_iff_lem_1739 h α β) (aux_iff_lem_1361 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : aux_sym_5527 E.n, γ ∈ E.aux_sym_5807 M → ∃ p, γ.1 = aux_sym_6869 ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine aux_eq_lem_2076 (aux_sym_4804.aux_eq_lem_11542 (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := aux_sym_1815 e u
    simp only [aux_eq_lem_2886, aux_eq_lem_1883 h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, aux_eq_zero_lem_1359, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.aux_sym_5807 M).inv_mem t)
  have e1 : p * q = 1 := aux_injective_lem_315 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := aux_injective_lem_315 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = aux_sym_352 e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem complex_eq_lem_384 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : E.aux_sym_905 (aux_sym_5035 e x x') = aux_sym_6869 ℂ e (D.aux_sym_905 x, D'.aux_sym_905 x') :=
  (congrArg (ad E.L ℂ) (aux_eq_lem_7802 x x')).trans (aux_eq_lem_1883 h _ _)
theorem complex_eq_lem_566 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : E.pm (aux_sym_5035 e x x') = aux_sym_6869 ℂ e (D.pm x, D'.pm x') := by
  rw [AuxStruct54.pm, complex_eq_lem_384 h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem complex_eq_lem_518 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : E.aux_sym_68 (aux_sym_5035 e x x') = aux_sym_6869 ℂ e (D.aux_sym_68 x, D'.aux_sym_68 x') := by
  rw [AuxStruct54.aux_sym_68, complex_eq_lem_384 h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem complex_eq_lem_179 (x : aux_sym_3583 D.n ℂ) (x' : aux_sym_3583 D'.n ℂ) : E.e2 (aux_sym_5035 e x x') = aux_sym_6869 ℂ e (D.e2 x, D'.e2 x') := by
  rw [AuxStruct54.e2, aux_eq_lem_1883 h, ← map_pow, ← map_smul, ← map_one (aux_sym_6869 ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.aux_sym_8136) {y x : aux_sym_3583 D.n ℝ} {y' x' : aux_sym_3583 D'.n ℝ}
include ch
theorem aux_eq_lem_3846 (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (aux_sym_5035 e y y') (aux_sym_5035 e x x') = aux_sym_5035 e (D.co y x) (D'.co y' x') := by
  have i := aux_eq_lem_9207 (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [AuxStruct54.co, complex_eq_lem_566 h, complex_eq_lem_566 h, aux_eq_lem_7802, ← map_one (aux_sym_6869 ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (aux_sym_6869 ℂ e (D.pm x, D'.pm x') *ᵥ aux_sym_5035 e (aux_sym_135 y) (aux_sym_135 y')))) i).trans ?_
  rw [aux_eq_lem_2886, aux_eq_lem_2886, aux_eq_lem_10558]; rfl
theorem aux_eq_lem_6504 (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (aux_sym_5035 e x x') = aux_sym_5035 e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [aux_eq_lem_15168 h]; exact aux_eq_lem_3846 h ch (aux_sym_4150 D) b (aux_sym_4150 D') b'
theorem complex_eq_lem_499 (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : aux_sym_5046 D.n ℂ) (g' : aux_sym_5046 D'.n ℂ) :
    E.aux_sym_9256 (aux_sym_6869 ℂ e (g, g')) (aux_sym_5035 e x x') = D.aux_sym_9256 g x * D'.aux_sym_9256 g' x' := by
  rw [AuxStruct54.aux_sym_9256, aux_eq_lem_6504 h ch b b', complex_eq_lem_179 h, aux_eq_lem_15168 h, complex_eq_lem_518 h, ← map_one (aux_sym_6869 ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, det_eq_lem_39]; rfl
omit h ch
theorem aux_decl_266 : AuxNs217 := fun D D' => ⟨aux_sym_4804.aux_sym_2382 D D', aux_sym_4804.aux_sym_2758 _ _, fun _ _ x x' => aux_sym_4804.aux_eq_lem_1883 x x', aux_sym_4804.aux_iff_lem_1557, rfl⟩
theorem aux_sym_17 (ch : N.aux_sym_8136) (lv : F.aux_sym_3085) : aux_sym_7822 := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (aux_iff_lem_81 h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨aux_sym_352 e a b, rfl⟩,
    fun _ b _ b' => ⟨aux_eq_lem_6504 h ch b b', complex_eq_lem_499 h ch b b'⟩⟩

end aux_sym_6671.aux_sym_2902.aux_sym_6279
