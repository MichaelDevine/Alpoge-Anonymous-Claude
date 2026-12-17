import Proofs.NumberField.NumberFieldMvpolyMatrix52
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.C
open MvPolynomial Module Matrix aux_sym_10004.AuxNs3998
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372)
noncomputable section
variable {f : aux_sym_5412 2} {R n J m : ℕ} {ι : Fin 3 → aux_sym_123 1} {q : aux_sym_123 2} {A : Fin 2 → aux_sym_123 2}

theorem aux_sym_2321 {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := aux_decl_548 (aux_le_lem_10082 h) hn le_rfl
theorem aux_sym_10381 {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (aux_eq_lem_8616 j k _).symm.trans_le (aux_lem_19385 _ (h.trans (Nat.le_add_right _ _)))
theorem aux_sym_158 : auxDef_10406 := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (AuxNs.aux_sym_328.aux_sym_3247 _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [aux_sym_10004.AuxNs3998.comp, AuxNs.aux_sym_328.aux_eq_lem_4287, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [aux_sym_10004.AuxNs3998.comp, AuxNs.aux_sym_328.aux_eq_lem_10283, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (AuxNs.aeval_eq_lem_68 (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem aux_eq_lem_15 (f : aux_sym_5412 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.aux_eq_lem_181, ← ih]; rfl
theorem aux_eq_lem_13378 (ι : Fin 3 → aux_sym_123 1) (t : auxDef_7064 1) (G : aux_sym_123 2) : eval (aux_sym_283 ι t) G = eval t (bind₁ ι G) := (aux_sym_10004.eval_eq_lem_132 _ _ _).symm
theorem aux_iff_lem_35 (h : aux_sym_7730 m ι q) {G : aux_sym_123 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (aux_sym_5256 aux_sym_7787 m ι q h).1 G (AuxNs781.mvpoly_eq_lem_164 g n).1
theorem sum_lem_39 {e : ℕ} (a : aux_sym_10576 e A) (c : Fin 2 → aux_sym_7787) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ aux_sym_7787 e).smul_mem _ (a i)
theorem aux_sym_9785 (h : aux_sym_7730 m ι q) {e : ℕ} (a : aux_sym_10576 e A) : aux_sym_235 0 ι A ↔ auxDef_8210 A q := by
  have k : ∀ c : Fin 2 → aux_sym_7787, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, aux_sym_5270, x0, x1, aux_sym_9368⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((aux_iff_lem_35 h (sum_lem_39 a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans aux_sym_5270))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (aux_iff_lem_35 h (sum_lem_39 a _)).1 ((k _).trans (by simpa only [← e] using aux_sym_9368))⟩
theorem mvpoly_eq_lem_83 (h : aux_sym_7730 m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem aux_sym_235.le (h : aux_sym_7730 m ι q) {e : ℕ} (a : aux_sym_10576 e A) (i : LinearIndependent aux_sym_7787 A) (d : aux_sym_235 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (aux_sym_9785 h a).1 d
  ((mvpoly_eq_lem_83 h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (sum_lem_39 a c).totalDegree_le
theorem AuxStruct76.aux_lem_504 (c : AuxStruct76 f R) {S : Finset ℕ} {G : aux_sym_123 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem AuxStruct76.card_le_of_finset_lem_51 (c : AuxStruct76 f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).aux_sym_233)
theorem AuxStruct76.aux_lem_117 (c : AuxStruct76 f R) {S : Finset ℕ} {G : aux_sym_123 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.card_le_of_finset_lem_51 S).trans (c.aux_lem_504 g fun j a => ⟨h j a, k j a⟩))
theorem aux_sym_2554.aux_sym_10774 (c : aux_sym_2554 f n J) : 0 < c.D := (c.pr 0).aux_sym_233.trans_le (c.le 0 (Nat.zero_le _))
theorem aux_sym_2554.aux_sym_5807 (c : aux_sym_2554 f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.aux_sym_10448.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.aux_sym_10774)).trans c.aux_sym_7269))
theorem aux_sym_2554.aux_decl_875 (c : aux_sym_2554 f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.aux_sym_5807 ((aux_decl_769 2 k ((Le.aux_decl_256 d).pow (Le.aux_decl_256 h))).trans l)
theorem eval_eq_zero_lem_11 (f : aux_sym_5412 2) {k : ℕ} {y : auxDef_7064 2} (h : eval y (f.pow k).aux_sym_211 = 0) : ∃ s, eval (f.aux_sym_387^[s] y) f.aux_sym_211 = 0 := by
  rw [f.finset_prod_eq_lem_17, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.aux_eq_lem_9012 s y ▸ ((f.pow s).aeval_eq_lem_87 y _).symm.trans h⟩

end
end AuxNs3482.C
