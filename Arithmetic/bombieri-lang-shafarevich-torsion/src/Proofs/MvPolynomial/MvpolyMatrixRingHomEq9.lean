import Proofs.MvPolynomial.MvpolyMatrixRingHomLe2
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly8

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998
open aux_sym_10004.K aux_sym_10004.T
open AuxNs (aux_sym_7787 AuxNs781)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem eventually_eq_lem_19 (g : ℕ → GL (Fin 3) aux_sym_7787) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in auxDef_11078, aux_sym_317 n (G.1 *ᵥ y) = (g n).1 *ᵥ aux_sym_317 n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in auxDef_11078, aux_sym_317 n (G *ᵥ y) = (g n).1 *ᵥ aux_sym_317 n y :=
    ⟨of fun i j => aux_sym_7426 aux_sym_7787 fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => eventually_eq_lem_49
      (f := ∑ j, (fun n => (g n).1 i j) * aux_sym_5381 (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show aux_sym_7426 aux_sym_7787 (aux_sym_5381 (y j)) = y j from aux_eq_lem_6385 _]; rfl) (map_sum (aux_sym_7426 aux_sym_7787) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => eventually_iff_lem_19.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (aux_sym_317 n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem aux_lem_22243 (den : AuxNs6173.auxDef_4243) (aux_sym_5201 : AuxNs6173.auxDef_6681) (aux_sym_6746 : aux_sym_2593) : auxDef_9365 := fun δ S f h_step_43354 A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := eventually_eq_lem_19 fun n => (S.d n).g
  have p : AuxNs11 (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).aux_sym_95, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in auxDef_11078, aux_sym_317 n (f.aux_sym_387^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (aux_sym_317 n y) := fun a y => by
    filter_upwards [h_step_43354.pow a, eventually_all.2 fun i => S.eventually_aeval_eq_of_mvpoly_lem_6 y ((f.pow a).F i)] with n u v
    rw [← f.aux_eq_lem_9012, ← u]
    exact funext v
  obtain ⟨G, aux_sym_6904, h_step_49723, p1, p2⟩ : ∃ G : AuxNs223 Q 2, AuxNs781 G ∧ AuxNs6173.AuxStruct101 (aux_sym_106 (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.aux_sym_387 y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, aux_sym_10825, G2⟩, p1, p2⟩ := aeval_eq_zero_of_prime_lem (g := g) den aux_sym_5201 (aux_lem_27614 p) f (S.two.trans_eq h_step_43354.1.symm)
      (fun y a b aux_sym_1303 e i j => (aux_iff_lem_1119 p).2 (aux_sym_6091.aux_decl_448 p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, aux_sym_1303, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).aux_sym_95))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (AuxNs781.mvpoly_eq_lem_164 (aux_sym_10825.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 aux_sym_10825.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := aux_lem_8950 p (z := fun α : G.support => G.coeff α) fun α => h_step_49723 α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in auxDef_11078, eval ((S.d n).g.1 *ᵥ aux_sym_317 n y) (aux_sym_158 n G) = 0 := fun y =>
    aux_sym_8031.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := eventually_lem_14 (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (aux_sym_158 n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (aux_sym_158 n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (aux_sym_158 n G)) a.2).symm.trans a.1
  have sub := eventually_lem_14 (p := fun n y => eval y (S.aux_decl_411 n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (aux_sym_158 n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.aeval_lem_2.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in auxDef_11078, ∃ t : auxDef_270 aux_sym_7787 1, t ≠ 0 ∧ aux_decl_70 t ≤ (S.d n).τ ∧
      aux_sym_5381 (algebraMap S.auxDef_206 Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.aux_decl_411 n A)) ∧
      aux_sym_5381 (algebraMap S.auxDef_206 Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.aux_decl_411 n B)) := fun z hz => by
    filter_upwards [hz, S.eventually_aeval_eq_of_mvpoly_lem_6 (fun i => (z (.inl i) : Q)) A, S.eventually_aeval_eq_of_mvpoly_lem_6 (fun i => (z (.inl i) : Q)) B, S.eventually_le_lem_29 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show aux_sym_317 n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← eval_eq_lem_132] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3 _ _).trans_le t1,
      (congrArg (aux_sym_5381 · n) (S.eval_eq_lem _ A)).trans a, (congrArg (aux_sym_5381 · n) (S.eval_eq_lem _ B)).trans b⟩
  obtain ⟨c, hc⟩ := aux_sym_6746 δ G.totalDegree S.two
  have i := aux_sym_5800.aux_decl_6
  have k := aux_sym_5800.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).aux_decl_444
  refine Subfield.mem_comap.2 ((aux_iff_lem_1119 S.aux_lem_33195).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.auxDef_206 Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.auxDef_206 Q (eval (z ∘ .inl) B) = aux_sym_9368 at e1 ⊢
  generalize algebraMap S.auxDef_206 Q (eval (z' ∘ .inl) A) = aux_sym_9616 at e2 ⊢
  generalize algebraMap S.auxDef_206 Q (eval (z' ∘ .inl) B) = aux_sym_647 at e2 ⊢
  filter_upwards [e1, e2, eventually_eq_lem_40 (x1 * aux_sym_647) (aux_sym_9368 * aux_sym_9616), eventually_eq_lem_26 x1 aux_sym_647, eventually_eq_lem_26 aux_sym_9368 aux_sym_9616, inv, sub, hc',
    mvpoly_eventually_eq_lem_5 (τ := Fin 3) (K := aux_sym_7787), eventually_lem_10 aux_sym_6904, mvpoly_eventually_eq_lem_6 G, aux_lem_13779 c, S.eventually_le_lem_29 0 G.totalDegree, S.aux_lem_15618 A B]
    with n e1 e2 r1 r2 aux_sym_1252 inv sub hc' co aux_sym_8277 dq cn lv aux_sym_1303
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, aux_sym_6438⟩ := e2
  obtain ⟨h_step_31902, aux_sym_4540⟩ := (S.d n).one
  rw [r1, r2, aux_sym_1252, a1, a2, a3, aux_sym_6438]
  refine (eval_le_lem_8 (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.aux_lem_27388 hA.1.2 n).aeval _ (S.aux_sym_297 n 0).hom.1)
    ((S.aux_lem_27388 (dg ▸ hB.1.2) n).aeval _ (S.aux_sym_297 n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.aux_sym_5807 n 0) 0 r aux_sym_8277 dq.le inv
      (le_trans (le_of_eq_of_le (congrArg aux_decl_70 (funext fun α => co G α)) (aux_sym_10004.X.aux_le_lem_1506 (fun α : (aux_sym_158 n G).support =>
        (⟨α, mem_support_iff.2 (aux_ne_zero_lem_212 (mem_support_iff.1 α.2))⟩ : G.support)) (aux_sym_317 n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [aux_sym_1303, map_mul, Function.iterate_zero_apply, ← eval_eq_lem_48, ← eval_eq_lem_48]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).aux_sym_95
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have aux_sym_5737 : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have aux_sym_2679 : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem aux_lem_17634 : auxDef_1676 := fun _ => aux_lem_22243

end aux_sym_10004.AuxNs3998
