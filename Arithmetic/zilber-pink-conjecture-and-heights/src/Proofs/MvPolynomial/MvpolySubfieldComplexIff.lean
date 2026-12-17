import Proofs.MvPolynomial.MvpolySubringSubfieldIff
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.MvPolynomial.MvpolyMatrixDet216
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.M
open MvPolynomial aux_sym_6671 AuxNs1671.T AuxNs1671.L AuxNs6218
open Finsupp (degree mapDomain)
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (aux_sym_223 mvpolyComplexCoeffDef_14 aux_sym_4243)
open aux_sym_2832 (Over aux_iff_lem_10 mvpoly_complex_of_subfield_lem_2 mvpoly_complex_of_subfield_lem eval_eq_lem_132 aux_sym_4696 co)
open aux_sym_2832.C (of_mvpoly_subfield_lem_7 aux_lem_1487 aux_sym_1403 eval_eq_of_complex_lem_14 aux_sym_18 aux_lem_29386)
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

theorem aux_iff_lem_720 (a : AuxStruct182) (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ↔ z.1 ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (aux_sym_2832.C.aux_lem_8873 a.l aux_sym_4960 h.1).le w
  have aux_sym_7858 : aux_sym_2832.aux_sym_358 z.1 = aux_sym_2832.aux_sym_358 x.1 := by rw [e]; ext i j; simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (aux_eq_lem_11551 i).symm.trans ((congrFun (sub_eq_zero.1 (aux_lem_2528.le u.2)) _).trans (aux_eq_lem_11551 i))
  · rw [show B.aux_decl_311 z = B.aux_decl_311 x from congrArg₂ (aux_sym_2902.aux_sym_297 B.e) (congrArg B.π aux_sym_7858) e]; exact ⟨aux_lem_4089 h, by simp⟩
theorem aux_lem_8352 (a : AuxStruct182) : auxDef_4306 := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(aux_sym_2838 _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := of_complex_lem_609 p (aux_sym_591 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (aux_iff_lem_720 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    of_complex_lem_365 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (aux_sym_47 δ) ((aux_iff_lem_720 a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem aux_decl_209 {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : AuxStruct182) (D : aux_sym_2832.AuxNs462 g r M 𝔲) (t : A → aux_sym_3628 (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ aux_sym_2832.aux_sym_10858 g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : aux_sym_223 X (mvpolyComplexCoeffDef_14 (fun p => aux_sym_5862 (co M (t p)) (ψ p)) K) W) :
    aux_sym_223 X (mvpolyComplexCoeffDef_14 (fun p => aux_sym_5862 (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := aux_lem_4905.1 c
  refine aux_decl_122 (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (eval_eq_of_complex_lem_21 _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    aux_sym_18 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f aux_sym_2417 => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => aux_sym_18 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => aux_sym_2832.C.aux_lem_15053 (by rw [aux_lem_17285, aux_lem_17285, of_mvpoly_lem_291 hP u.1, of_mvpoly_lem_291 hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with aux_sym_18 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * aux_sym_1403 (co M (t q)) δ * ∑ d ∈ P.support with aux_sym_18 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * aux_sym_1403 (aux_sym_5862 (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = aux_sym_1403 (co M (t q)) (mapDomain Prod.fst d) * aux_sym_1403 (co M (t q)) δ := by
      rw [← aux_sym_2832.C.aux_eq_lem_2507, hj _ (Finset.mem_image_of_mem _ w), aux_sym_2832.C.sum_prod_eq_of_finset_lem_2]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, eval_eq_of_complex_lem_14, Sum.elim_comp_inr, aux_sym_2832.C.eq_of_complex_lem_480, aux_lem_17285,
      of_mvpoly_lem_291 hP (Finset.mem_filter.1 w).1, eq_of_complex_lem_363]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (sum_mem_of_mvpoly_complex_lem_3 fun d _ => ((mvpoly_complex_of_subfield_lem (o d)).mul (prod_mem_of_complex_finset_lem_3 fun _ _ => mvpoly_complex_of_subfield_lem_2 _ _)).mul
    (of_mvpoly_subfield_lem_7 (aux_lem_1487 K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (aux_sym_2832.C.aux_sym_4106 _ _ _ (fun S => ?_) f aux_sym_2417))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (aux_sym_2832.C.aux_iff_lem_1413.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((aux_sym_2832.C.aux_lem_8873 a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((eval_eq_of_complex_lem_21 _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [eq_of_complex_lem_363, eq_of_complex_lem_363, aux_sym_2832.C.aux_eq_lem_8435 a.l a.b.hB1 m (aux_sym_2832.C.aux_lem_6210 D.symm S.toAdd.2), mul_assoc, mul_assoc (aux_sym_9078.ex _), mul_comm (_ * _)]; rfl

theorem aux_sym_378 (x : AuxStruct44) {D : AuxStruct54} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : aux_sym_5527 D.n} (d : δ ∈ D.aux_sym_5807 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, aux_sym_5591 (θ y) fun j => eval (θ (aux_sym_47 δ y)) (G j) := by
  obtain ⟨k, -, aux_sym_4002⟩ := b.full
  choose G g1 g2 using fun j => (aux_sym_4002 1 _).1 (((aux_sym_10665.P.aux_lem_1976 x.cone x.aux_sym_6753 x.lv D).2.2 _ _ _ (AuxStruct23.aux_decl_416 x.lv (inv_mem d))).2.1 M
    ((aux_sym_4002 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((AuxStruct23.aux_sym_373 x.lv x.cone x.aux_sym_4794 D).2 _ le_rfl).aux_sym_9316 ⟨_, inv_mem d⟩
    (AuxStruct23.aux_sym_9938 x.lv d u))), funext fun j => by rw [← g2 j _ (AuxStruct23.aux_sym_9938 x.lv d u), aux_sym_10665.aux_sym_120, AuxStruct23.aux_sym_3653]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : AuxStruct182) {𝒯} (b : aux_sym_2832.DetComplexDerivStruct g r M 𝒯) (D : aux_sym_2832.AuxNs462 g r M 𝔲) {γ : aux_sym_9078.aux_sym_5458 (g + r)} (h : aux_sym_2832.AuxNs3229 γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_5591 (D.θ T) fun i => c i * D.θ (aux_sym_9078.aux_sym_47 γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := aux_sym_2832.C.aux_eq_lem_16590 D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (aux_sym_1403 ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => aux_lem_29386 b (aux_sym_2832.aux_sym_9938 a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (aux_sym_2832.C.aux_iff_lem_1413.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change aux_sym_1403 _ _ = _ * (_ * aux_sym_1403 _ _)
  rw [hι, aux_sym_2832.C.aux_eq_lem_2940, ← hN i, ← aux_sym_2832.C.eq_of_complex_lem_480, ← aux_sym_2832.C.eq_of_complex_lem_632]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem aux_sym_7999 (a : AuxStruct182) (x : AuxStruct44) : finrankSubfieldComplexDef := fun g => aux_sym_2832.AuxNs1460.mono (a.b.fld_134 g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.aux_sym_4840 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := aux_sym_2832.C.aux_eq_lem_16590 D
  have mm : ∀ {γ δ}, aux_sym_2832.AuxNs3229 γ → δ ∈ B.D.aux_sym_5807 3 → ∀ p ∈ B.X r, aux_sym_192 γ δ p ∈ B.X r := fun u v p h =>
    ⟨aux_sym_2832.aux_sym_9938 a.G a.l u h.1, AuxStruct23.aux_sym_9938 x.lv v h.2⟩
  have fwd : ∀ {γ δ}, aux_sym_2832.AuxNs3229 γ → δ ∈ B.D.aux_sym_5807 3 → ∀ f ∈ aux_sym_4243 (AuxNs6218.aux_sym_2838 D.θ θ), ∃ f' ∈ aux_sym_4243 (AuxNs6218.aux_sym_2838 D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (aux_sym_192 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a aux_sym_9404 D u
    obtain ⟨G, g1, g2⟩ := aux_sym_378 x b (AuxStruct23.aux_mem_lem_1826 x.lv (AuxStruct23.aux_decl_416 x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (aux_sym_3067 hP (of_complex_lem_365 (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_eq_lem_132 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, aux_sym_5862, mul_assoc]
    exact congrArg _ ((aux_eq_lem_11194 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(aux_sym_2838 _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨aux_sym_7737 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => aux_lem_1487 K _) (mvpoly_complex_of_subfield_lem_2 K)
      (fun p w => ⟨⟨aux_lem_29386 aux_sym_9404 w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, eval_of_complex_lem _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      aux_decl_209 a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((aux_iff_lem_720 a D.symm ((aux_lem_4905.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (aux_sym_2832.aux_lem_7420 a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (aux_sym_2832.aux_lem_7420 a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), aux_lem_25809 a u δ h.1]⟩⟩⟩
  · simp only [eval_eq_of_complex_lem_14, one_mul]
    exact aux_sym_2832.C.aux_lem_7989 hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := aux_lem_4905.1 h
    obtain ⟨u1, aux_sym_8753⟩ := (aux_iff_lem_720 a D.symm (s w)).1 u
    exact h z ⟨u1.1, aux_sym_8753 ▸ (s w).2⟩ fun f y e => (aux_sym_2832.aux_lem_28813 y (of_complex_lem_365 ((D.sep _ (s w).1 _ u1.1).2 (aux_sym_2832.aux_mem_lem_2483 _ u1))
      ⟨1, one_ne_zero, by rw [aux_sym_8753, one_smul]⟩)).2 (e p w)
  · have e1 : aux_sym_2832.aux_sym_332 K (AuxNs6218.aux_sym_2838 D.θ θ p) = _ := eq_of_complex_lem_473 a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : aux_sym_2832.aux_sym_332 K (AuxNs6218.aux_sym_2838 (co M) θ p) = _ := eq_of_complex_lem_473 a.k.hRK (aux_lem_29386 aux_sym_9404 w.1) (b.model.ne _ w.2)
    obtain ⟨aux_sym_1323, aux_sym_1492, -, aux_sym_9620⟩ := ((a.b.aux_sym_10487 g r M c 𝒮 hg 𝔲 D).2.1 (aux_sym_4696 K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left aux_sym_1323 _, Nat.add_le_add_left aux_sym_1492 _, fun s => congrArg _ (aux_sym_9620 fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact eval_eq_zero_of_mvpoly_complex_lem_23 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((aux_iff_lem_720 a D.symm w).2 ⟨u, rfl⟩)) rfl
      (aux_sym_591 (aux_lem_29386 aux_sym_9404 u.1) (b.model.ne _ w.2)) hP o
end AuxNs1671.M
