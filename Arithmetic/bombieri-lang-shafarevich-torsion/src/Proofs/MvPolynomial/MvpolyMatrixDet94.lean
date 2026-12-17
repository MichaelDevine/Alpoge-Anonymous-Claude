import Proofs.MvPolynomial.MvpolyPolyMatrixIff2
import Proofs.MvPolynomial.MvpolyMatrixDet113
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq5
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly8
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
variable {δ : ℕ} (S : AuxNs274 δ) {f : AuxNs.aux_sym_328 S.auxDef_206 2}
def aux_sym_261 (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.aux_sym_5807 n j)
def auxDef_140 (n : ℕ) (j : ℤ) : aux_sym_10004.aux_sym_328 aux_sym_7787 1 (aux_sym_261 S n j) := ((S.d n).C.φ (S.aux_sym_5807 n j)).map (S.d n).σ
theorem aux_sym_302 (hf : S.AuxNs706 f) (j : ℤ) : ∀ᶠ n in auxDef_11078, 0 < aux_sym_261 S n j ∧ aux_sym_261 S n j ≤ δ ^ 2 ∧ aux_sym_261 S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : aux_sym_7787, c ≠ 0 ∧ ∀ i, bind₁ (auxDef_140 S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.aux_decl_411 n (f.F i)) := by
  filter_upwards [S.eventually_le_lem_29 j 1, hf.2] with n ⟨_, l1, aux_sym_1247⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, aux_sym_7098⟩ := (S.d n).C.step (S.aux_sym_5807 n j) (by omega)
  rw [← l1] at s1 aux_sym_7098
  have e0 : 0 < aux_sym_261 S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.aux_sym_297 n j).aux_sym_233).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (auxDef_140 S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.aux_decl_411 n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (aux_sym_7098 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.aux_sym_297 n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((auxDef_140 S n j).aux_ne_zero_lem_431 e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem eventually_ne_zero_lem_14 (hf : S.AuxNs706 f) (j : ℤ) {A : aux_sym_7951 S.auxDef_206 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in auxDef_11078, ∃ c : aux_sym_7787, c ≠ 0 ∧
    bind₁ (auxDef_140 S n j).F (bind₁ (S.ι n (j + 1)) (S.aux_decl_411 n A)) = C c * bind₁ (S.ι n j) (S.aux_decl_411 n (f.pull A)) := by
  filter_upwards [aux_sym_302 S hf j, S.eventually_eq_of_mvpoly_lem_6 f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.aux_decl_411 n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact AuxNs.aeval_eq_lem_68 (S.aux_lem_27388 h n) (C c) _
theorem aux_sym_7269 (hf : S.AuxNs706 f) (u : S.AuxNs4102) (j : ℤ) : ∀ K, ∀ᶠ n in auxDef_11078, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (aux_sym_302 S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), aux_sym_302 S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem aux_lem_102 (j : ℤ) (a : aux_sym_360) : ∀ᶠ n in auxDef_11078, aux_sym_317 n (S.p j a) = aux_sym_283 (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => eventually_eq_lem_13 fun n => aux_sym_283 (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem aux_sym_874 {j : ℤ} {a : aux_sym_360} {A : aux_sym_7951 S.auxDef_206 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in auxDef_11078, eval (a.at n).rep (bind₁ (S.ι n j) (S.aux_decl_411 n A)) = 0 :=
  S.aeval_lem_2.trans (eventually_congr ((aux_lem_102 S j a).mono fun n h => by rw [h, eval_eq_lem_132]; rfl))
theorem eventually_eq_lem_9 (j : ℤ) (a : aux_sym_360) : ∀ᶠ n in auxDef_11078, (S.φ j a).at n = aux_decl_78 (auxDef_140 S n j) (a.at n) := eventually_eq_lem_13 _
theorem aux_sym_5963 {j : ℤ} {a b : aux_sym_360} : S.φ j a = b ↔ ∀ᶠ n in auxDef_11078, aux_decl_78 (auxDef_140 S n j) (a.at n) = b.at n :=
  eventually_iff_lem_19.trans (eventually_congr ((eventually_eq_lem_9 S j a).mono fun _ h => Eq.congr_left h))
theorem mvpoly_det_eq_lem_3 (f : AuxNs.aux_sym_328 S.auxDef_206 2) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n f.aux_sym_211 = (of fun i j => pderiv j (S.aux_decl_411 n (f.F i))).det := by
  choose P hP using fun i => eq_of_mvpoly_lem_195 (map (algebraMap S.auxDef_206 Q) (f.F i))
  filter_upwards [eventually_eq_of_mvpoly_lem_9 (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => eventually_eq_of_mvpoly_lem_9 (P i)] with n a b
  rw [eq_of_ring_hom_lem_25, eq_of_ring_hom_lem_25] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (aux_sym_158 n) (eq_of_ring_hom_lem_25 _ f.F)).trans a
theorem alg_hom_subfield_exists_lem (f : AuxNs.aux_sym_328 S.auxDef_206 2) (A B : aux_sym_7951 S.auxDef_206 2) : ∃ s : Finset Q, ∀ u,
    AuxStruct101 (Subfield.closure s) (map (algebraMap S.auxDef_206 Q) (f.pull^[u] A)) ∧
      AuxStruct101 (Subfield.closure s) (map (algebraMap S.auxDef_206 Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : aux_sym_7951 Q 2), P.coeffs ⊆ s → AuxStruct101 (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.auxDef_206 Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.auxDef_206 Q) A).coeffs ∪ (map (algebraMap S.auxDef_206 Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (of_mvpoly_subfield_lem_3 fun i => ?_) (of_mvpoly_subfield_lem_3 fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.auxDef_206 Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem aux_sym_2818 (hf : S.AuxNs706 f) (u : S.AuxNs4102) {aux_sym_2857 : ℤ → ℕ → Finset aux_sym_918} {aux_sym_7528 : ℤ → ℕ → aux_sym_918 → Finset aux_sym_918}
    (ln : ∀ j, ∀ᶠ n in auxDef_11078, aux_sym_5109 (aux_decl_78 (auxDef_140 S n j)) (aux_sym_261 S n j) (aux_sym_2857 j n) (aux_sym_7528 j n))
    (P : ℕ → ℤ → ℕ → aux_sym_918 → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in auxDef_11078, ∃ T : Finset aux_sym_918, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in auxDef_11078, ∀ a, P v (j + 1) n (aux_decl_78 (auxDef_140 S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in auxDef_11078, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in auxDef_11078, ∃ T : Finset aux_sym_918, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, aux_sym_302 S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.aux_sym_2818 T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize aux_sym_261 S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (aux_sym_7269 S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end aux_sym_10004.AuxNs3998.U
