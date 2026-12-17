import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly153
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.M.AuxNs4730
open MvPolynomial Finset aux_sym_4729.K aux_sym_6671 aux_sym_6671.aux_sym_4702

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem eval_sum_eq_of_complex_lem_4 (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (AuxNs165.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def aux_sym_3254 (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (aux_sym_3597 : auxDef_12621) (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (d : aux_sym_7604 R Y) (p : ∀ i l, AuxNs30 R (P i l))
include aux_sym_3597 b n d p
theorem aux_decl_247 : aux_sym_7604 (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := aux_sym_1728.aux_sym_10768 aux_sym_3597 b
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) d).comp
  have := fun i l => (aux_sym_360.aux_decl_157 (K := ℂ) (s := aux_sym_10768 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact aux_sym_10488 (aux_sym_10768 b) 9
theorem aux_decl_328 (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : auxDef_6426 ℂ (A 12 R) y)
    (l i : ι) : aux_sym_7604 (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, aux_sym_3254 Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := aux_sym_1728.aux_sym_10768 aux_sym_3597 b
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, aux_sym_2733 (aux_sym_10768 b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : aux_sym_8737 ℂ (aux_sym_10768 b) y 12 := ⟨hy⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) d).comp
  have := fun i l => (aux_sym_360.aux_decl_157 (K := ℂ) (s := aux_sym_10768 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := aux_sym_360.comp₂ (g := E e) (inferInstance : aux_sym_360 ℂ (aux_sym_10768 b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold aux_sym_3254
  exact aux_sym_10488 (aux_sym_10768 b) 40
end
theorem mem_of_complex_lem_113 {z : ℂ} (h : aux_sym_1701 R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (AuxNs165.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : AuxNs30 R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (aux_sym_283 w t) P₀ :=
  (aux_sym_4565 (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => mem_of_complex_lem_113 (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (aux_sym_283 w t))
theorem aux_sym_347 {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, AuxNs30 R (P i l))
    (aux_sym_2431 : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, aux_sym_3254 Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_4293 w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (aux_sym_283 x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [aux_sym_283])))
  refine aux_sym_3657.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V aux_sym_9048
  rw [hs, ← eval_sum_eq_of_complex_lem_4]
  refine aux_decl_777 aux_sym_2431 (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [eval_sum_eq_of_complex_lem_4] using (u w a).1) (fun x a b z i => ?_) a ay ((eval_sum_eq_of_complex_lem_4 ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c aux_sym_5336 aux_sym_5555 V aux_sym_9048 i
  rw [map_mul, map_prod, eval_sum_eq_of_complex_lem_4] at z
  rw [eval_sum_eq_of_complex_lem_4, eval_sum_eq_of_complex_lem_4]
  exact aux_sym_299 b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem aux_lem_16503 (aux_sym_3597 : auxDef_12621) (aux_sym_1733 : auxDef_5996) (aux_sym_638 : complexDef_149) {F : ℕ → ℕ} (g : AuxStruct114 F) (en : complexDef_352 F) : complexCardDef (aux_sym_8270 F) := fun T m R m0 ι _ u ξ j aux_sym_10144 n' h_step_32192 hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → aux_sym_67 m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.aux_lem_13039 m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have aux_sym_5053 := fun k => b.trans (AuxNs924.aux_le_lem_2368 k R)
  have c1 : ∀ k, aux_decl_368 ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (AuxNs924.aux_le_lem_2368 k R))
  have aux_sym_3994 : ∀ x (P : MvPolynomial m.κ aux_sym_4014), T.ev x (aeval m.z P) = aeval (aux_sym_6799 m x) P := fun x => comp_aeval_apply _ _
  have aux_sym_2431 : ∀ w, w ∈ Set.range (aux_sym_6799 m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (aux_sym_6799 m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.aux_sym_8060 w)).trans (and_congr_right' (forall_congr' fun P => by rw [← aux_sym_3994, map_eq_zero_iff _ h_step_32192]))
  choose P p1 p2 aux_sym_838 using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (aux_sym_6799 m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (aux_sym_3994 x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, h_step_28263⟩ := (aux_sym_1733 Unit (m.κ → ℂ) _ (aux_sym_5053 9) (Nat.zero_le _) (c1 9) _ (aux_decl_247 aux_sym_3597 b n d p1) () () _ ⟨⟨ξ, rfl⟩, aux_sym_838⟩).1
  rw [AuxNs924.aux_eq_lem_6854] at h_step_28263
  have aux_sym_9215 := aux_sym_638.1 Unit (m.κ → ℂ) _ (aux_sym_5053 _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) h_step_28263
  rw [AuxNs924.aux_eq_lem_6854] at aux_sym_9215
  have h_step_20990 : ∀ i, aux_sym_6799 m x₀ i ∈ Q := fun i => mem_of_complex_lem_113 (aux_sym_9215 (i, ()))
  obtain ⟨l, aux_sym_7933⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : aux_sym_4014, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, h_step_20990 i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ aux_sym_7933⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have aux_sym_6589 : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap aux_sym_4014 ℂ) (U i)).coeff a) (aux_sym_6799 m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap aux_sym_4014 ℂ) (U i)) (w := aux_sym_6799 m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * aux_sym_6799 m x i) = aux_sym_6799 m (Units.mk0 s s0 • x) from
        funext fun i => ((m.aux_sym_7014 i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : aux_sym_3254 (· ∈ Set.range (aux_sym_6799 m)) P Subtype.val (aux_sym_6799 m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap aux_sym_4014 ℂ) (U i)).coeff a := by
    refine ⟨?_, (aux_sym_6589 _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [aux_sym_6589]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ h_step_32192).1 ((h _ ((map_ne_zero_iff _ h_step_32192).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((aux_sym_1733 (m.κ → ℂ) ℂ _ (aux_sym_5053 40) (c1 40) (K.P.aux_sym_105 (aux_sym_5053 40) (k := 1)) _ (aux_decl_328 aux_sym_3597 b n d p1 n' ((box j).2.trans ((AuxNs924.aux_sym_32 (by omega) (by omega)).trans
    (AuxNs924.aux_le_lem_5047 (k := 1) b))) (fun a i => ((box j).1 a i).trans aux_sym_10144) aux_sym_9215 l i) () _ _ ⟨_, un, (aux_sym_6589 ξ i).symm⟩).2
      (aux_sym_347 p1 aux_sym_2431 ⟨x₀, rfl⟩ h_step_20990 (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [AuxNs924.aux_eq_lem_6854] at r
  have f : ∀ x, x ≤ F x := fun x => (AuxNs924.aux_le_lem_2368 9 x).trans (g.le x)
  have l1 := (AuxNs924.aux_le_lem_2368 (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (AuxNs924.aux_le_lem_2368 _ R)) _).1 ξ h_step_32192 (by rw [map_smul]; exact r))).2.2.1 j (aux_sym_10144.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, AuxNs924.aux_sym_2248 s1 (((g.mono.iterate 2 (aux_sym_4136 g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end aux_sym_4729.M.AuxNs4730
