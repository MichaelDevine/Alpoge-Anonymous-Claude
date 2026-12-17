import Proofs.Matrix.MatrixSubmoduleComplex14
import Proofs.Matrix.MatrixDetFinrankEq24
import Proofs.Matrix.MatrixDetLinearMap21
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_2246
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.L AuxNs1671.MatrixDetNs37 AuxNs6218 aux_sym_2832.LT.AuxNs4376
open aux_sym_2902.aux_sym_6279 (aux_sym_5035 aux_eq_lem_7112 aux_eq_lem_10558 aux_eq_lem_10637 aux_iff_lem_1301 aux_eq_zero_lem_1992 aux_eq_lem_2886)
open aux_sym_9078 (aux_sym_3628 AuxNs196)
open aux_sym_2832 (aux_sym_241 aux_sym_8626 auxDef_2505 aux_sym_5776 aux_sym_2836)
open aux_sym_2832.AuxNs5361 (aux_eq_lem_11550 aux_eq_lem_1984 aux_eq_lem_7029 aux_iff_lem_429 aux_iff_lem_94 aux_eq_lem_10105)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_9351 {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem aux_sym_8241 {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := aux_sym_4674 (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => aux_sym_9351 (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => aux_sym_9351 (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (aux_sym_9351 (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (aux_sym_9351 (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ ν : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
  {P : Matrix (Fin B.aux_sym_9779.n) (Fin n) ℚ} {E₂ : AuxStruct54} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def aux_sym_10910 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] AuxNs196 ((g + g) + (r + r)) ℚ where
  toFun x := aux_sym_5776 (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [aux_eq_lem_11550, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [aux_eq_lem_7029, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def aux_sym_5105 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] aux_sym_3583 E₂.n ℚ where
  toFun x := aux_sym_5035 e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [aux_eq_lem_7112, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [aux_eq_lem_10558, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev aux_sym_6691 (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem aux_eq_lem_10419 (x y : Fin n ⊕ Fin n → ℚ) : aux_sym_10910 e (aux_sym_6691 D x y) = ⁅aux_sym_10910 e x, aux_sym_10910 e y⁆ :=
  (congrArg₂ aux_sym_5776 ((e.aux_sym_1028 _).2.2 _) ((e.aux_sym_1028 _).2.2 _)).trans (by rw [← aux_eq_lem_1984, ← aux_eq_lem_10236, ← aux_eq_lem_10236]; rfl)

variable (a : AuxStruct182)
include a
theorem linear_map_complex_eq_zero_lem_4 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ aux_sym_94 D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = aux_sym_241 (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← aux_eq_lem_13155, mulVec_smul, mul_smul, show I • aux_sym_3042 ℂ e.α *ᵥ μ = _ from aux_sym_5336.symm]
    exact funext fun i => by simp [φ, aux_sym_135]
  · rw [← eq_of_linear_map_complex_lem_7, map_smul, show (2 * I) • aux_sym_822 e.ρ μ = _ from aux_sym_5555.symm, (a.l.aux_sym_8447 g r _ k.1).2.2.1, eq_of_linear_map_complex_lem_13]
    refine ⟨_, _, congrFun₂ (congrArg₂ aux_sym_241 ?_ (Matrix.ext fun i j => by simp [φ, aux_sym_2832.aux_sym_267])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem aux_sym_9828 {w d x y z : aux_sym_3583 n ℚ} {c : ℚ} (aux_sym_2416 : e.α *ᵥ w = 0) (aux_sym_9490 : ∃ v S, e.ρ w = aux_sym_241 (-1) 0 v S) (q : ∃ v S, e.ρ d = aux_sym_241 c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, aux_sym_9490⟩ := aux_sym_9490
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.aux_sym_1008 g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = aux_sym_241 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = aux_sym_241 0 0 (v + t • v) (S + t • (aux_sym_2832.aux_sym_6869 v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.aux_sym_1028 w).2.2, q, aux_sym_9490, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [aux_sym_9078.aux_sym_2941]) (by simp [aux_sym_9078.aux_sym_2941]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, aux_sym_9490, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, aux_eq_lem_5909, aux_sym_2416, aux_eq_zero_lem_1359, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show aux_sym_2832.aux_sym_6869 v₀ 0 = 0 by simp [aux_sym_2832.aux_sym_6869], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem linear_map_complex_eq_lem_6 (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_2832.aux_sym_10858 g r) {A} (u : A ∈ aux_sym_2832.aux_decl_215 g 𝔲) :
    ∃ Z ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (aux_sym_2832.aux_sym_8744 Z - aux_sym_2832.aux_sym_8744 T).map φ = A := by
  have M := a.l.aux_sym_1008 g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, -⟩ := (a.l.fld_558 g r).2.1 _ h.2 (aux_sym_2832.aux_sym_4028 T) (aux_sym_2832.aux_sym_9323 T + aux_sym_3042 ℂ S)
    (((a.l.fld_558 g r).1 T h).2.1.add ((aux_sym_4960 S s).map _))
  generalize aux_sym_2832.aux_sym_283 _ _ _ = Z at aux_sym_7014 aux_sym_619 aux_sym_2634 aux_sym_6603
  replace aux_sym_619 : aux_sym_2832.aux_sym_358 Z = aux_sym_2832.aux_sym_358 T := aux_sym_619
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (aux_sym_2832.aux_sym_8744 Z - aux_sym_2832.aux_sym_8744 T).map φ = aux_sym_241 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.aux_sym_8447 g r _ aux_sym_7014).2.2.1, (a.l.aux_sym_8447 g r _ h).2.2.1, aux_sym_619, aux_sym_2634, aux_sym_6603, sub_eq_add_neg (aux_sym_241 _ _ _ _), ← neg_one_smul ℂ (aux_sym_241 _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, eq_of_linear_map_complex_lem_13, ← eq_of_matrix_lem_18]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨aux_sym_7014, aux_sym_2832.AuxNs5361.aux_lem_3956.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem aux_sym_3635 {T T' Z Z' : aux_sym_3628 (g + r)} (h : aux_sym_2836 T T' ∈ aux_sym_2832.aux_sym_10858 _ _) (h' : aux_sym_2836 Z Z' ∈ aux_sym_2832.aux_sym_10858 _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (aux_sym_2832.aux_sym_8744 (aux_sym_2836 Z Z') - aux_sym_2832.aux_sym_8744 (aux_sym_2836 T T')).map φ = aux_sym_5776 ((aux_sym_2832.aux_sym_8744 Z - aux_sym_2832.aux_sym_8744 T).map φ) ((aux_sym_2832.aux_sym_8744 Z' - aux_sym_2832.aux_sym_8744 T').map φ) := by
  rw [aux_eq_lem_13227 a.l.aux_sym_8447 _ _ h, aux_eq_lem_13227 a.l.aux_sym_8447 _ _ h', aux_eq_lem_1984, aux_eq_lem_6203 _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = aux_sym_8626 (e.ρ x))
include p
theorem aux_sym_229 {x y t w : aux_sym_3583 n ℚ} {c : ℚ} (aux_sym_2416 : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = aux_sym_241 (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ aux_sym_2832.low ℚ g j = c • aux_sym_2832.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := (aux_sym_4828 e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [eq_of_matrix_lem_130, mulVec_sub, sub_eq_zero] at aux_sym_5336 aux_sym_5555
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.aux_sym_1008 g r).2.1 ℚ _ (-c)).1 ⟨(e.aux_sym_1028 (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (aux_eq_lem_15271 a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, aux_sym_5336, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := aux_sym_9828 e a aux_sym_2416.1 aux_sym_2416.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, aux_sym_5555, sub_sub_cancel, sub_self]))
variable (q : aux_sym_2902.auxDef_688 (E := E₂) e₂)
include q
theorem aux_eq_lem_3916 (x y : Fin n ⊕ Fin n → ℚ) : aux_sym_5105 e P e₂ (aux_sym_6691 D x y) = ad E₂.L ℚ (aux_sym_5105 e P e₂ x) *ᵥ aux_sym_5105 e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, aux_eq_lem_6952 e a p, mulVec_mulVec]
  (congrArg₂ (aux_sym_5035 e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (aux_eq_lem_2886 _ _ (_, _))).symm
theorem aux_sym_105 {𝔥} {G : aux_sym_5898 E₂.n} (m : μ ∈ aux_sym_94 D μ₀) (m' : ν ∈ aux_sym_94 D μ₀) : AuxNs21 B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, auxDef_2505 A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, aux_sym_10910 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ aux_sym_5105 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := complex_eq_lem_269 e a p m
  obtain ⟨l, l1, aux_sym_1247⟩ := complex_eq_lem_269 e a p m'
  have b := ((a.l.fld_172 g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : aux_sym_2832.aux_sym_8744 (aux_sym_2836 (e.σ μ).1 (e.σ ν).1) ∈ aux_sym_2832.aux_sym_13 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, aux_sym_10910 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [aux_eq_lem_13227 a.l.aux_sym_8447 _ _ b, aux_sym_5336, l1, ← aux_eq_lem_7029, Submodule.smul_mem_iff _ (by simp)]
    exact aux_sym_2832.AuxNs5361.aux_lem_3956.trans (forall_congr' fun φ => by rw [aux_eq_lem_6203 _ φ.map_zero, eq_of_linear_map_complex_lem_7, eq_of_linear_map_complex_lem_7]; rfl)
  have h2 : aux_sym_2902.aux_sym_297 e₂ (B.aux_decl_311 (e.σ μ)) (B.aux_decl_311 (e.σ ν)) ∈ aux_sym_4713 G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, aux_sym_5105 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.aux_lem_1289, show aux_sym_135 (aux_sym_2902.aux_sym_297 e₂ _ _) = aux_sym_5035 e₂ (aux_sym_135 _) (aux_sym_135 _) from aux_eq_lem_10637 _ _ ofReal, aux_sym_5555, aux_sym_1247, ← aux_eq_lem_10558,
      Submodule.smul_mem_iff _ I_ne_zero, aux_lem_3956]
    exact forall_congr' fun φ => by rw [show φ ∘ aux_sym_5035 e₂ _ _ = aux_sym_5035 e₂ (φ ∘ _) (φ ∘ _) from aux_eq_lem_10637 _ _ φ, aux_eq_lem_13155, aux_eq_lem_13155]; rfl
  have x : ∀ z ∈ B.X r, B.aux_decl_311 z ∈ B.E.X := fun z k => (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem aux_sym_62 {G} (m : μ ∈ aux_sym_94 D μ₀) (t : aux_sym_3127 D G) (ne : (aux_sym_347 D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, aux_sym_305 𝔲 𝔥 ∧ {z | AuxNs21 B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' aux_sym_347 D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 (g + g) (r + r)).2.1
  have M := (a.l.fld_172 g r g r).1
  let 𝔨 : aux_sym_9078.Lie ((g + g) + (r + r)) := { G.map (aux_sym_10910 e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, aux_eq_lem_10419 e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, auxDef_2505 A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ aux_sym_94 D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, aux_sym_10910 e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (complex_eq_lem_269 e a p m).1
    have l := (complex_eq_lem_269 e a p m').1
    exact (((aux_sym_105 e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, aux_lem_29828⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (aux_sym_10910 e)).map (aux_sym_5105 e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (aux_sym_2832.AuxNs5361.aux_lem_3956.2 fun φ =>
      ⟨?_, aux_sym_2832.AuxNs5361.aux_lem_3956.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.aux_sym_4960.2 _).1 (aux_sym_2832.AuxNs5361.aux_lem_3956.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.aux_sym_4960.2 _).1 (aux_sym_2832.AuxNs5361.aux_lem_3956.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [aux_sym_3635 a h.1 b, d, d']
    exact congrArg₂ aux_sym_5776 (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : aux_sym_5898 n), ∀ y ∈ (⊤ : aux_sym_5898 n), ad D.L ℚ x *ᵥ y ∈ (⊤ : aux_sym_5898 n) := fun _ _ _ _ => trivial
    have m' : μ ∈ aux_sym_108 D μ₀ ⊤ := ⟨m, aux_lem_3956.2 fun _ => trivial⟩
    have o := aux_lem_9887 e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, aux_sym_2832.AuxNs5361.aux_lem_3956.2 fun φ => by
      obtain ⟨x, -, k⟩ := (aux_sym_2832.AuxNs5361.aux_lem_3956.1 h.1.2.2 φ).1
      rw [aux_eq_lem_13227 a.l.aux_sym_8447 _ _ h.1.1, aux_eq_lem_6203 _ φ.map_zero] at k
      exact (aux_iff_lem_1768 e s).2 ⟨_, trivial, (aux_eq_lem_10105 k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, aux_lem_33201.2 fun φ => by
      obtain ⟨x, -, k⟩ := aux_lem_33201.1 h.2.2.2 φ
      exact (aux_eq_lem_12813 e p).ge ⟨_, trivial, ((aux_iff_lem_1301 ..).1 (k.trans (aux_eq_lem_10637 _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, aux_sym_8241.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, aux_sym_9368⟩, aux_sym_9616⟩, y, ⟨aux_sym_2778, h_step_28263⟩, y2⟩ := ((aux_sym_105 e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := linear_map_complex_eq_zero_lem_4 e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := aux_sym_8241.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (aux_sym_10910 e (x - y))).1 (by rw [map_sub, aux_sym_9368]; exact sub_mem aux_sym_9616 h_step_28263)
    have g1 := add_mem (sub_mem x1 aux_sym_2778) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine aux_sym_9351 (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (aux_sym_229 e a p (k μ m) (aux_eq_lem_10105 aux_sym_9368).1 ((aux_iff_lem_1301 ..).1 y2).1 ((aux_iff_lem_94 d).1 l).1 rfl rfl rfl) i
    · exact congrFun (aux_sym_229 e a p (k μ₁ b) (aux_eq_lem_10105 aux_sym_9368).2 ((aux_iff_lem_1301 ..).1 y2).2 ((aux_iff_lem_94 d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (aux_sym_105 e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, aux_sym_8241.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨aux_sym_8241.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (aux_sym_9351 (aux_eq_lem_10419 e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, aux_eq_lem_3916 e a p q x y⟩

theorem aux_decl_16 {𝔥} {G₂ : aux_sym_5898 E₂.n} (s : aux_sym_305 𝔲 𝔥) (m : μ ∈ aux_sym_94 D μ₀) (m' : ν ∈ aux_sym_94 D μ₀) (h : AuxNs21 B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, aux_sym_3127 D G ∧ aux_sym_347 D μ₀ μ G = {μ' ∈ aux_sym_94 D μ₀ | AuxNs21 B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (aux_sym_10910 e) ⊓ G₂.comap (aux_sym_5105 e P e₂), ⟨fun x u y v => ⟨(aux_sym_9351 (aux_eq_lem_10419 e x y) (𝔥.lie_mem u.1 v.1) :),
    (aux_sym_9351 (aux_eq_lem_3916 e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      aux_sym_8241.trans ((aux_sym_105 e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.aux_sym_4960.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.aux_sym_1008 g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (aux_sym_4828 e (R := ℚ)).2 ⟨B.aux_sym_10830.1 (by rw [eq_of_matrix_lem_130, p, z, aux_eq_lem_15271 a, map_zero]), aux_eq_zero_lem_1819 e (k := 1) (D.low b)⟩
  have k := (complex_eq_lem_269 e a p m).1.1
  have l := (complex_eq_lem_269 e a p m').1.1
  have o : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, T ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, aux_sym_7014, φ, aux_sym_619⟩ := linear_map_complex_eq_lem_6 a e.aux_sym_4960.1 k c
  obtain ⟨Z', h_step_51088, φ', h_step_1699⟩ := linear_map_complex_eq_lem_6 a e.aux_sym_4960.1 l c
  have s1 := s _ _ h.1 _ aux_sym_7014 _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ h_step_51088
  have t1 := aux_sym_2832.AuxNs5361.aux_lem_3956.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := aux_sym_2832.AuxNs5361.aux_lem_3956.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [aux_sym_3635 a h.1.1 s1.1, aux_sym_619, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [aux_sym_3635 a h.1.1 s2.1, h_step_1699, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (aux_sym_9351 ((congrArg₂ (aux_sym_5035 e₂) h0 (mulVec_zero (H e P))).trans aux_eq_zero_lem_1992) G₂.zero_mem :)⟩,
    t2, (aux_sym_9351 ((congrArg₂ (aux_sym_5035 e₂) (mulVec_zero (H e P)) h0).trans aux_eq_zero_lem_1992) G₂.zero_mem :)⟩

omit e p q in
theorem aux_lem_9015 : auxDef_404 := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := aux_eq_lem_1108 e a
  ⟨fun _ => aux_sym_62 e a p q m, fun _ _ s _ => aux_decl_16 e a p q s m⟩

end AuxNs1671.aux_sym_2246
