import Proofs.Derivation.DerivationMatrixDetEq10
import Proofs.Matrix.MatrixComplexAnalyticEq2
import Proofs.Derivation.DerivationMatrixSubmoduleEq6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895)
open aux_sym_298.aux_sym_9507 (aux_mem_lem_2691)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n N : ℕ} {c : AuxNs165 μ n} {y : aux_sym_3583 D.n ℝ} {ι κ κ' : Type}
local notation "w243174" => algebraMap ℂ (aux_sym_601.M μ)

variable (μ y) in
def AuxNs3395 (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, aux_sym_9184 μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem AuxNs3395.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : AuxNs3395 μ y S S') (h' : AuxNs3395 μ y T T') :
    AuxNs3395 μ y (S * T) (S' * T') := fun i j => aux_sym_9184.aux_sym_39 hy (fun k => (h i k).mul hy (h' k j)) univ
theorem AuxNs3395.const (S : Matrix ι κ ℂ) : AuxNs3395 μ y (S.map aux_sym_2996) S := fun i j => aux_sym_9184.const hy (S i j)
theorem aux_sym_9184.aux_decl_262 [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, aux_sym_9184 μ y (u i) (u' i)) (h' : ∀ i, aux_sym_9184 μ y (v i) (v' i)) :
    aux_sym_9184 μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := aux_sym_9184.aux_sym_39 hy (fun k => (h k).mul hy (h' k)) univ
theorem aux_sym_9184.int (z : ℤ) : aux_sym_9184 μ y z z := (congrArg (aux_sym_9184 μ y · _) (map_intCast aux_sym_2996 z)).mp (aux_sym_9184.const hy _)
theorem AuxNs3395.det {S : aux_sym_5046 N μ.M} {S'} (h : AuxNs3395 μ y S S') : aux_sym_9184 μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact aux_sym_9184.aux_sym_39 hy (fun σ => (aux_sym_9184.int hy _).mul hy (aux_sym_9184.aux_decl_100 hy (fun i => h _ _) univ)) univ
theorem AuxNs3395.aux_decl_296 {s : Fin N → aux_sym_5046 N μ.M} {s'} (h : ∀ i, AuxNs3395 μ y (s i) (s' i)) {u u'} (h' : ∀ i, aux_sym_9184 μ y (u i) (u' i)) :
    AuxNs3395 μ y (aux_decl_296 s u) (aux_decl_296 s' u') := fun i j => by
  rw [aux_sym_7961.aux_decl_296, aux_sym_7961.aux_decl_296, Matrix.sum_apply, Matrix.sum_apply]
  exact aux_sym_9184.aux_sym_39 hy (fun k => (h' k).mul hy (h k i j)) univ
theorem AuxNs3395.aux_sym_62 : AuxNs3395 μ y (1 : aux_sym_5046 N μ.M) 1 := (congrArg (AuxNs3395 μ y · 1) (Matrix.map_one _ (map_zero aux_sym_2996) (map_one aux_sym_2996))).mp (.const hy 1)
theorem AuxNs3395.aux_decl_130 {S : aux_sym_5046 N μ.M} {S'} (h : AuxNs3395 μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ AuxNs3395 μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (aux_sym_9184.aux_sym_256 hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (AuxNs3395.aux_sym_62 hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem aux_eq_lem_10933 {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, aux_sym_9184 μ x a z ∧ aux_sym_9184 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, aux_sym_9184 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.aux_sym_191 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem eventually_nhds_mem_lem_5 [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem aux_sym : ∃ S : aux_sym_5046 D.n μ.M, ∀ x ∈ D.X, AuxNs3395 μ x S (aux_sym_10665.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map aux_sym_2996 *ᵥ μ.v) + aux_sym_2996 2⁻¹ • (ad D.L μ.M (K.B.map aux_sym_2996 *ᵥ μ.v) * ad D.L μ.M (K.B.map aux_sym_2996 *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : AuxNs3395 μ x (ad D.L μ.M (K.B.map aux_sym_2996 *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    AuxNs3395.aux_decl_296 m (fun k i j => aux_sym_9184.int m _) fun k => aux_sym_9184.aux_decl_262 m (AuxNs3395.const m K.B k) (μ.hom x m).2.1
  rw [aux_sym_10665.P.E, ← (K.bij.2 x m).2.2, AuxStruct54.e2, sq]
  exact ((AuxNs3395.aux_sym_62 m i j).add m (Z i j)).add m ((aux_sym_9184.const m _).mul m (Z.mul m Z i j))
end
theorem aux_lem_15671 [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun i => (μ.hom _ aux_sym_10665.P.aux_sym_4150).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ aux_sym_10665.P.aux_sym_4150).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => aux_sym_8407 i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => aux_sym_6691 i))).and_eventually (.and self_mem_nhdsWithin
      ((eventually_nhds_mem_lem_5 aux_sym_10665.P.aux_sym_4150 aux_sym_8407).and (eventually_nhds_mem_lem_5 aux_sym_10665.P.aux_sym_4150 aux_sym_5404)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (aux_sym_6691 i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (aux_sym_9184.aux_decl_100 m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem aux_eq_lem_14196 {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → aux_sym_9184 μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := aux_lem_15671 fun _ : Unit => a
  aux_eq_lem_10933 m (((eventually_nhds_mem_lem_5 m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem eq_of_alg_hom_complex_lem {α : aux_sym_5046 D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.AuxNs1905 α π) (p' : μ.AuxNs1905 α π') (a : μ.M) : π a = π' a :=
  aux_eq_lem_14196 fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem eq_of_det_alg_hom_lem {α : aux_sym_5046 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (aux_decl_38 α).det) (p : μ.AuxNs1905 α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (aux_decl_38 α).map aux_sym_2996 = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [sum_eq_lem_272 c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← alg_hom_complex_eq_of_det_lem c u p]
  exact funext fun k => by rw [AuxNs165.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem eq_of_ring_hom_list_lem_2 {A : Type} [CommRing A] {P : aux_sym_6279 A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.aux_sym_3864 w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((eq_of_matrix_lem_667 ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem matrix_eq_lem_2 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem eq_of_matrix_lem_921 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem aux_sym_2202 (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (aux_sym_7230 : auxDef_1437) (r : c.aux_sym_8954 y) {z : aux_sym_3583 D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.aux_sym_905 y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      aux_sym_6671.N.AuxNs120 D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • aux_sym_135 y) = -I • aux_sym_135 y + p ∧ aux_sym_2312 D (z - (-I • aux_sym_135 y + p)) := by
  obtain ⟨k, v⟩ := (aux_sym_7230 D K μ n c).2 y r
  have e := aux_sym_298.aux_sym_9507.eq_of_complex_lem_411 (aux_mem_lem_2691 r.1) (z - -I • aux_sym_135 y)
  have aux_sym_3129 : D.aux_sym_905 y *ᵥ aux_sym_135 y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (aux_eq_lem_10312 (aux_sym_135 y) (aux_sym_135 y)) k)
  have q := (k (z - -I • aux_sym_135 y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [aux_sym_298.aux_sym_9507.aux_eq_lem_4368, aux_sym_3129]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.aux_sym_68 y *ᵥ (z - -I • aux_sym_135 y) = p at e q
  have e' : D.aux_sym_905 y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have aux_sym_10146 : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact aux_sym_298.aux_sym_9507.aux_sym_9490 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_298.aux_sym_9507.aux_sym_8728 (aux_mem_lem_2691 r.1)) (aux_sym_298.aux_sym_9507.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • aux_sym_135 y) = p := by
    rw [mulVec_smul, aux_eq_lem_10312, show ad D.L ℂ (aux_sym_135 y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, aux_sym_10146, (aux_sym_1524 D).1 _ aux_sym_10146, ?_, by rwa [← sub_sub]⟩
  rw [AuxStruct54.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, aux_eq_lem_14178, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (aux_eq_lem_10312 p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ψ : T.F →+* μ.M} (aux_sym_3262 : aux_decl_878 μ o m ψ) {x : T.X}
theorem aux_injective_lem_259 : Function.Injective T.ι := IsFractionRing.injective _ _
theorem aux_eq_lem_9955 (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem alg_hom_lem_50 (c : aux_sym_4014) : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R c) := fun s x => by simp
theorem aux_sym_961 (i : m.κ) : m.z i ∈ T.aux_sym_35 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem det_lem_41 (g : T.G) : IsUnit (aux_decl_38 (o.mat g)).det := isUnit_det_of_right_inverse (B := aux_decl_38 (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem aux_sym_10978 {g : T.G} {π} (p : aux_sym_5800 g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, aux_eq_lem_9955, aux_eq_lem_9955, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ aux_injective_lem_259).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem aux_exists_lem_87 (a : AuxStruct245 m n) (h : a.AuxStruct101 x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, aux_sym_961 _, _, aux_sym_961 _, m.aux_sym_7014 _, m.aux_sym_7014 _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include aux_sym_3262
theorem aux_eq_lem_3427 (va : auxDef_663) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.AuxNs1905 (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := aux_sym_3262.pull g π₀ q
  rw [eq_of_alg_hom_complex_lem p p1, ← p2, aux_sym_10978 q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem aux_sym_9377 (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((aux_sym_3262.val _ _ _).1 (aux_lem_360 h)).1
theorem aux_lem_33411 (va : auxDef_663) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((aux_sym_3262.val _ _ _).1 (aux_lem_360 v)).2 ▸ h)), rfl⟩⟩
theorem aux_decl_412 [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.AuxNs1905 (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent aux_sym_4014 z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have aux_sym_5370 : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 aux_sym_8244 using fun j => aux_sym_3262.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact aux_sym_9377 aux_sym_3262 hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [aux_sym_5370] at g1 aux_sym_8244 ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (aux_sym_8244 j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have aux_sym_2745 : ∀ q : aux_sym_4014, ∃ f : L, ψ f = aux_sym_2996 q := fun q => by
    obtain ⟨f, p⟩ := (T.aux_sym_1453 _).2 ⟨0, algebraMap aux_sym_4014 _ q, algebraMap aux_sym_4014 _ 1, alg_hom_lem_50 _, alg_hom_lem_50 _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, alg_hom_lem_50 _,
      alg_hom_lem_50 _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (aux_eq_lem_14196 fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (aux_sym_9184.const (μ := μ) p _).2.symm ▸ (aux_sym_3262.val _ _ _).1 (aux_lem_360 (this x))
  choose u hu using aux_sym_2745
  let W := Submodule.span aux_sym_4014 (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite aux_sym_4014 W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis aux_sym_4014 W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((aux_sym_9184.aux_decl_100 hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (aux_sym_9184.aux_sym_39 hy (fun i => aux_sym_9184.smul hy (β i).1 ⟨aux_sym_9377 aux_sym_3262 hL _, z i⟩) univ).2

end aux_sym_6671.aux_sym_7961.P
