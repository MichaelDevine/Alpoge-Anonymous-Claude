import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7
import Proofs.Matrix.MatrixRingHomAlgHom8
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe11
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs5054.AuxNs6001
open Matrix Complex Filter Topology AuxNs1657 AuxNs3862
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_8275 aux_sym_10662 aux_sym_324 aux_sym_9938 aux_eq_lem_10405)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
open aux_sym_10665 (aux_sym_364)
open aux_sym_9078 (aux_sym_5591)
open MvpolyMatrixNs20 (aux_lem_11087 of_complex_lem_678 of_complex_lem_712 aux_lem_12434)
variable {D : AuxStruct54} (K : AuxStruct76 D) (Y : aux_sym_4729.aux_sym_6445.aux_sym_9860 D)
def aux_sym_4233 (N : ℕ) (γ : aux_sym_5527 D.n) (x : aux_sym_3583 D.n ℝ) (i : Fin (Y.r N)) : ℂ := aux_sym_10665.aux_sym_120 D γ (Y.w N) (Y.η N · i) x
def aux_sym_1065 (c : aux_sym_8668 D) (N : ℕ) (B : aux_sym_5046 (Y.r N) ℂ) (γ : aux_sym_5527 D.n) (A : aux_sym_5046 (Y.r N) ℂ) (β : aux_sym_5527 D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ aux_sym_4233 Y N γ x) i) fun x => (A *ᵥ aux_sym_4233 Y N β x) i
def aux_sym_3505 (c : aux_sym_8668 D) (N : ℕ) (u : aux_sym_5046 D.n ℤ) (A : aux_sym_5046 (Y.r N) ℂ) (γ β : aux_sym_5527 D.n) : Prop :=
  aux_sym_3395 (ZMod N) u * aux_sym_3395 (ZMod N) γ.1 = aux_sym_3395 (ZMod N) β.1 * aux_sym_3395 (ZMod N) u ∧ aux_sym_1065 K Y c N 1 γ A β
structure aux_sym_7954 (ζ : ℂ) (c : aux_sym_8668 D) (u : ℕ → aux_sym_5046 D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  aux_sym_4775 : K.aux_sym_733 c (Y.w 3) (Y.η 3) (Y.η 3)
  one : aux_sym_2711 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N')
  wr : ∀ N, 0 < N → aux_sym_9497 (aux_sym_3395 (ZMod N) (u N))
  aux_sym_3262 : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.aux_sym_5807 3, ∃ β ∈ D.aux_sym_5807 3, aux_sym_3505 K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.aux_sym_5807 3, ∃ γ ∈ D.aux_sym_5807 3, aux_sym_3505 K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : aux_sym_5527 D.n} {x y : aux_sym_3583 D.n ℝ} {c d : aux_sym_8668 D} {A B A' B' : aux_sym_5046 (Y.r N) ℂ} {f g : aux_sym_6710 D} {ζ : ℂ}
  {u v : ℕ → aux_sym_5046 D.n ℤ} (cn : aux_sym_10665.auxDef_10560) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef) (it : auxDef_4442) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (c2 : F.aux_sym_2246) (aux_sym_3759 : 0 < N) (aux_sym_5246 : 3 ∣ N)

include it in
theorem aux_sym_7617 (a : f ∈ D.aux_sym_4913) (b : g ∈ D.aux_sym_4913) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ MvpolyMatrixNs20.aux_lem_29820 isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include aux_sym_7353 in
theorem aux_sym_1065.mul (h : aux_sym_1065 K Y c N B γ A β) (C : aux_sym_5046 (Y.r N) ℂ) : aux_sym_1065 K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ aux_sym_4233 Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ aux_sym_4233 Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using of_complex_lem_678 aux_sym_7353 (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((aux_sym_7353 D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine aux_lem_11087 aux_sym_7353 (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include aux_sym_3759 aux_sym_5246
theorem aux_decl_68 {F : Fin (Y.r N) → aux_sym_6710 D} (h : ∀ i, D.AuxStruct153 N (Y.w N) (F i)) : ∃ A : aux_sym_5046 (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N aux_sym_3759 aux_sym_5246).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include aux_sym_6198 in
theorem aux_sym_4243 (h : β ∈ D.aux_sym_5807 3) (A : aux_sym_5046 (Y.r N) ℂ) (i) : D.AuxStruct153 N (Y.w N) fun x => (A *ᵥ aux_sym_4233 Y N β x) i := by
  have := fun j => ((aux_sym_6198 D).2.2 β _ _ (aux_lem_7335 h)).2.1 N ((Y.bs N aux_sym_3759 aux_sym_5246).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := aux_sym_10006 D) fun j (_ : j ∈ Finset.univ) => (aux_sym_10006 D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show aux_sym_4233 Y N β (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ Y.w N • aux_sym_4233 Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit aux_sym_3759 aux_sym_5246 in
theorem aux_eq_lem_15789 (h : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) : aux_sym_4233 Y N (β * γ) x = (D.aux_sym_9256 (aux_sym_364 D γ) x ^ Y.w N)⁻¹ • aux_sym_4233 Y N β (aux_sym_47 γ x) :=
  funext fun _ => (Ab.aux_sym_7718 cn h hx).symm.trans (div_eq_inv_mul _ _)
omit aux_sym_3759 aux_sym_5246 in
theorem aux_eq_lem_565 (h : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) (i) :
    aux_sym_10665.aux_sym_120 D γ (Y.w N) (fun x => (A *ᵥ aux_sym_4233 Y N β x) i) x = (A *ᵥ aux_sym_4233 Y N (β * γ) x) i := by
  rw [aux_eq_lem_15789 cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem aux_eq_lem_3312 (h : δ ∈ D.aux_sym_5807 N) (hx : x ∈ D.X) : aux_sym_4233 Y N δ x = Y.η N x :=
  funext fun i => aux_lem_12434 cn ((Y.bs N aux_sym_3759 aux_sym_5246).2.2.2.1 i) h hx
theorem eq_of_zmod_lem_64 (h : γ ∈ D.aux_sym_5807 3) (h' : β ∈ D.aux_sym_5807 3) (e : aux_sym_3395 (ZMod N) γ.1 = aux_sym_3395 (ZMod N) β.1) (hx : x ∈ D.X) : aux_sym_4233 Y N γ x = aux_sym_4233 Y N β x :=
  funext fun i => MvpolyMatrixNs20.aux_eq_lem_411 cn ((Y.bs N aux_sym_3759 aux_sym_5246).2.2.2.1 i) h (aux_lem_24660 (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem aux_sym_294 (h : γ ∈ D.aux_sym_5807 3) (e : ∀ x ∈ D.X, A *ᵥ aux_sym_4233 Y N γ x = A' *ᵥ aux_sym_4233 Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N aux_sym_3759 aux_sym_5246).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.aux_sym_9256 (aux_sym_364 D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (aux_sym_9938 (aux_lem_7335 (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← aux_eq_lem_15789 cn (inv_mem h) x.2, mul_inv_cancel, aux_eq_lem_3312 cn aux_sym_3759 aux_sym_5246 (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem aux_decl_321 (h : γ ∈ D.aux_sym_5807 3) (h' : β ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ aux_sym_4233 Y N γ x = A *ᵥ aux_sym_4233 Y N β x) :
    aux_sym_3395 (ZMod N) γ.1 = aux_sym_3395 (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N aux_sym_3759 aux_sym_5246).2.1
  have aux_sym_7167 := pow_ne_zero (Y.w N) (aux_sym_8275 cn (aux_lem_7335 h) hx).1
  have aux_sym_4350 := pow_ne_zero (Y.w N) (aux_sym_8275 cn (aux_lem_7335 h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (aux_sym_9938 (aux_lem_7335 h) hx) _ (aux_sym_9938 (aux_lem_7335 h') hx)).1 ⟨_, div_ne_zero aux_sym_4350 aux_sym_7167, funext fun i =>
    ((div_eq_iff aux_sym_4350).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [aux_sym_4233, aux_sym_10665.aux_sym_120, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (aux_decl_202 c2 (mul_mem (inv_mem h') (mul_mem (aux_sym_10111 aux_sym_5246 d1) h)) hx (by
    rw [aux_sym_10662, aux_sym_10662, ← d2, Ab.aux_sym_3653])), Units.val_mul, map_mul, aux_sym_8451 d1, one_mul]
include aux_sym_7353 it aux_sym_6198
omit cn in
theorem aux_sym_1065.aux_sym_73 (h : γ ∈ D.aux_sym_5807 3) (h' : γ' ∈ D.aux_sym_5807 3) (a : aux_sym_1065 K Y c N B γ A β) (b : aux_sym_1065 K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ aux_sym_4233 Y N γ x = B' *ᵥ aux_sym_4233 Y N γ' x := fun x m => funext fun i =>
  aux_sym_7617 it (aux_sym_4243 aux_sym_6198 aux_sym_3759 aux_sym_5246 h B i).1 (aux_sym_4243 aux_sym_6198 aux_sym_3759 aux_sym_5246 h' B' i).1 c.ok.1 ((Ab.nhds_iff_lem K aux_sym_7353 (a i)).1 (b i)) x m
omit cn in
theorem aux_sym_1065.r (h : β ∈ D.aux_sym_5807 3) (h' : β' ∈ D.aux_sym_5807 3) (a : aux_sym_1065 K Y c N B γ A β) (b : aux_sym_1065 K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ aux_sym_4233 Y N β x = A' *ᵥ aux_sym_4233 Y N β' x := fun x m => funext fun i =>
  aux_sym_7617 it (aux_sym_4243 aux_sym_6198 aux_sym_3759 aux_sym_5246 h A i).1 (aux_sym_4243 aux_sym_6198 aux_sym_3759 aux_sym_5246 h' A' i).1 c.ok.2.1 ((MatrixRingHomNs6.aux_sym_1952 aux_sym_7353 (a i)).1 (b i)) x m
theorem aux_sym_1065.det (h : γ ∈ D.aux_sym_5807 3) (a : aux_sym_1065 K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul aux_sym_7353 (of fun _ j => c.σ.symm (v j))
  have b' := a.mul aux_sym_7353 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : aux_sym_5046 (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := aux_sym_294 cn aux_sym_3759 aux_sym_5246 h (b.aux_sym_73 aux_sym_7353 it aux_sym_6198 aux_sym_3759 aux_sym_5246 h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem aux_sym_1065.aux_sym_5933 (h : β ∈ D.aux_sym_5807 3) (a : aux_sym_1065 K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, aux_sym_1065 K Y c N A γ 1 β → aux_sym_1065 K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
  have := aux_sym_1065.det (c := d) cn aux_sym_7353 it aux_sym_6198 aux_sym_3759 aux_sym_5246 h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul aux_sym_7353 A⁻¹⟩
omit it aux_sym_6198 in
theorem aux_sym_3505.aux_sym_62 {u} (w : IsUnit (aux_sym_3395 (ZMod N) u)) (h : β ∈ D.aux_sym_5807 3) (a : aux_sym_3505 K Y c N u A 1 β) : aux_sym_1065 K Y c N 1 1 A 1 := fun i =>
  aux_lem_11087 aux_sym_7353 (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [eq_of_zmod_lem_64 cn aux_sym_3759 aux_sym_5246 h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit aux_sym_3759 aux_sym_5246

theorem aux_sym_7954.aux_decl_130 (h : aux_sym_7954 K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ aux_sym_7954 K Y ζ d v ∧
    ∀ N, 0 < N → aux_sym_3395 (ZMod N) (v N) * aux_sym_3395 (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : ℕ → aux_sym_5046 D.n ℤ, ∀ N, aux_sym_3395 (ZMod N) (v N) = (aux_sym_3395 (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (aux_sym_3395 (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → aux_sym_3395 (ZMod N) (v N) * aux_sym_3395 (ZMod N) (u N) = 1 := fun N a => by rw [aux_sym_6589, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.aux_sym_4775 j), aux_iff_lem_1224.2 (by
    rw [aux_sym_6589, aux_iff_lem_1224.1 h.one, map_one, inv_one]), fun N N' a b => aux_iff_lem_1224.2 (by
      rw [aux_sym_6589, aux_iff_lem_1224.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((aux_decl_44 b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => aux_sym_6589 N ▸ (h.wr N a).aux_decl_130, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, aux_sym_1247⟩ := h.aux_sym_3262 N a b
  have k : ∀ γ ∈ D.aux_sym_5807 3, ∀ β, aux_sym_3505 K Y c N (u N) A γ β → aux_sym_3505 K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : aux_sym_1065 K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(aux_lem_14198 (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (aux_sym_3395 (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.aux_sym_5933 cn aux_sym_7353 it aux_sym_6198 a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (aux_sym_1247 β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it aux_sym_6198 in
theorem aux_sym_7954.mul (h : aux_sym_7954 K Y ζ c u) (h' : aux_sym_7954 K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    aux_sym_7954 K Y ζ b fun N => v N * u N := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, -, -, -, i⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, by rw [aux_sym_8407, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.aux_sym_4775 j) (h'.aux_sym_4775 j), aux_iff_lem_1224.2 (by
    rw [map_mul, aux_iff_lem_1224.1 h.one, aux_iff_lem_1224.1 h'.one, ← map_mul, mul_one]), fun N N' a b => aux_iff_lem_1224.2 (by
      rw [map_mul, map_mul, aux_iff_lem_1224.1 (h.co N N' a b), aux_iff_lem_1224.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, aux_sym_1247⟩ := h.aux_sym_3262 N a n
  obtain ⟨A', m1, aux_sym_1112⟩ := h'.aux_sym_3262 N a n
  have k : ∀ γ β δ, aux_sym_3505 K Y c N (u N) A γ β → aux_sym_3505 K Y d N (v N) A' β δ → aux_sym_3505 K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul aux_sym_7353 A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (aux_sym_1112 δ m).elim fun β s => (aux_sym_1247 β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include aux_sym_822 in
theorem mk_one (el : nhdsNormExpDef) (c : aux_sym_8668 D) (h : δ ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → aux_sym_2711 N (u N) δ.1) :
    ∃ d : aux_sym_8668 D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = aux_sym_47 δ y ∧ aux_sym_7954 K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, aux_sym_5663⟩ := MatrixRingHomNs6.aux_sym_62 (K := K) aux_sym_7353 c (aux_eq_lem_10405 (aux_lem_7335 h)).1 hy ((aux_eq_lem_10405 (aux_lem_7335 h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.aux_sym_4913, ∀ g, (∀ x ∈ D.X, g x = aux_sym_10665.aux_sym_120 D δ w f x) → K.J d w g f := fun w f m g k =>
    aux_sym_5663 w f ((it D f).1.1 m.1 _ (aux_sym_9938 (aux_lem_7335 h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, aux_decl_659, Ab.aux_eq_lem_2265 K aux_sym_822 h hx, aux_sym_10665.aux_sym_120])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (aux_lem_12434 cn (b i) h m).symm,
    aux_iff_lem_1224.2 ((aux_iff_lem_1224.1 (e 3 three_pos)).trans ((aux_sym_8451 h).trans (map_one _).symm)), fun N N' a b => aux_iff_lem_1224.2
      ((aux_iff_lem_1224.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (aux_decl_44 b (aux_iff_lem_1224.1 (e N' a))).symm),
    fun N a => aux_iff_lem_1224.1 (e N a) ▸ aux_lem_28238 el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := aux_decl_68 a n (aux_sym_4243 (Y := Y) aux_sym_6198 a n (inv_mem h) 1)
  have k : ∀ β ∈ D.aux_sym_5807 3, aux_sym_3505 K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [aux_iff_lem_1224.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (aux_sym_4243 aux_sym_6198 a n m A i).1 _ fun x hx => by
        have q := aux_sym_9938 (aux_lem_7335 (mul_mem m h)) hx
        rw [aux_eq_lem_565 cn h hx, aux_eq_lem_15789 cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← aux_eq_lem_3312 cn a n (one_mem _) q, ← mulVec_smul,
          ← aux_eq_lem_15789 cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end aux_sym_6671.aux_sym_2962.AuxNs5054.AuxNs6001
