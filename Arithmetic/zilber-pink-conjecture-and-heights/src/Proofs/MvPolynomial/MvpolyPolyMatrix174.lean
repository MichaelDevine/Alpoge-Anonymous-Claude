import Proofs.General.AuxLemmas1036
import Proofs.MvPolynomial.MvpolyFinsetCard24
import Proofs.MvPolynomial.MvpolyPolyComplex26
import Proofs.Matrix.MatrixDetTraceDefs5

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.K.R
open MvPolynomial Matrix Function AuxNs924 P
abbrev aux_sym_4014 := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [AuxNs165 ℂ γ]
instance {b : aux_sym_6058 R} : aux_sym_5171 auxDef_12410 (aux_sym_10768 b) := aux_sym_4970.aux_lem_10622.aux_sym_10768 b
theorem aux_sym_7019 (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem aux_sym_5606 (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem aux_le_lem_9120 (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance h_step_38950 {b : aux_sym_6058 R} [h : aux_sym_2733 (aux_sym_10768 b) n j] : aux_sym_2733 (aux_sym_10768 b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (aux_sym_7019 k j R)⟩
theorem complex_le_of_card_lem [Fintype σ] (h : Fintype.card σ ≤ n) : aux_decl_368 ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable aux_sym_4014 := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem aux_mem_lem_1340 {z : ℂ} (h : aux_sym_1701 n z) : z ∈ aux_sym_4014 :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem aux_lem_29793 {Q : MvPolynomial σ aux_sym_4014} : AuxNs30 n (map (algebraMap aux_sym_4014 ℂ) Q) ↔ AuxNs30 n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap aux_sym_4014 ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨aux_sym_7484 _, aux_sym_2284 _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : AuxNs30 n P) : ∃ Q : MvPolynomial σ aux_sym_4014, AuxNs30 n Q ∧ map (algebraMap aux_sym_4014 ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, aux_mem_lem_1340 (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, aux_lem_29793.1 h, rfl⟩
theorem aux_lem_27216 {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : AuxNs30 n P) : AuxNs30 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ aux_sym_738 (aux_lem_863 (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem complex_lem_224 {a : α} {c : β} (h : aux_sym_9152 ℂ n a c) (l : n ≤ R) : aux_sym_9152 ℂ R a c := fun x => (h x).imp fun _ q => ⟨aux_sym_2248 q.1 l, q.2⟩
theorem aux_sym_4293 (a : α) : {c : β | aux_sym_9152 ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (AuxNs165.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (AuxNs165.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (AuxNs165.ι ℂ (α × ℂ)) aux_sym_4014) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap aux_sym_4014 ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (AuxNs165.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def aux_sym_8586 (n : ℕ) {B : Type} [CommRing B] [Algebra aux_sym_4014 B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ aux_sym_4014), p.natDegree ≤ n ∧
  (∀ i, AuxNs30 n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[aux_sym_4014] B) c = 0 ∧ p.map (aeval a : _ →ₐ[aux_sym_4014] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem complex_aeval_of_mvpoly_lem_3 {P : MvPolynomial σ aux_sym_4014} (h : AuxNs30 n P) : aux_sym_7951 ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap aux_sym_4014 ℂ) P), aux_lem_27216 (fun _ _ => congrArg Prod.fst) (aux_lem_29793.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : aux_sym_6058 R)
include b
theorem aux_sym_5053 (j : ℕ) : aux_sym_6058 (A j R) := aux_sym_5606 j b
theorem alg_hom_complex_of_mvpoly_lem (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ aux_sym_4014)} (d : p.natDegree ≤ R) (h : ∀ i, AuxNs30 R (p.coeff i)) :
    aux_sym_7951 ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[aux_sym_4014] ℂ) w.2 := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨s⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨d⟩
  have := fun l => (aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) (complex_aeval_of_mvpoly_lem_3 (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact aux_sym_68 (aux_sym_10768 b) 6
variable (p : aux_decl_368 ℂ α ≤ R) (q : aux_decl_368 ℂ β ≤ R)
include p q
theorem complex_lem_138 : aux_sym_7604 (A 9 R) fun x : α × β => aux_sym_9152 ℂ R x.1 x.2 := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨p⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (AuxNs165.ι ℂ (α × ℂ)) ℂ // AuxNs30 R P} => (aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) (show aux_sym_7951 ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) (co (aux_lem_13574 (K := ℂ) (α := β) (aux_sym_105 b)) l)).comp
  have : aux_sym_7604 (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (AuxNs165.ι ℂ (α × ℂ)) ℂ // AuxNs30 R P}, ev (x.1, AuxNs165.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    aux_sym_10488 (aux_sym_10768 b) 9
  simpa only [Subtype.exists, exists_prop, aux_sym_9152, ne_eq] using this
theorem aux_sym_7314 {S : α × β → Prop} (h : aux_sym_7604 (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ aux_sym_9152 ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → aux_sym_9152 ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  aux_sym_7019 2 j R ▸ aux_sym_4970.aux_lem_6471 α β _ (aux_sym_5053 b j) (aux_sym_5606 j p) (aux_sym_5606 j q) _ h () a c m
theorem complex_lem_368 {a : α} {c : β} (h : auxDef_6426 ℂ (A j R) a) (r : aux_sym_9152 ℂ (A j R) a c) : auxDef_6426 ℂ (A (j + 1) R) c :=
  aux_sym_7019 1 j R ▸ AuxNs6209.aux_sym_8548.1 α β _ (aux_sym_5053 b j) (aux_sym_5606 j p) (aux_sym_5606 j q) a c h r
omit p in
theorem aux_lem_5139 {S : β → Prop} (h : aux_sym_7604 (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ auxDef_6426 ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → auxDef_6426 ℂ (A (j + 5) R) c) := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨q⟩
  have u : aux_decl_368 ℂ Unit ≤ R := aux_sym_5 (aux_sym_10768 b) _ 0
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h).comp
  have := aux_sym_7314 b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (aux_sym_10488 (aux_sym_10768 b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, complex_lem_368 b u q nofun r.2⟩, fun r => complex_lem_368 b u q nofun (this.2 r).1⟩
variable (r : aux_decl_368 ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem complex_lem_357 {S : (α × β) × γ → Prop} (h : aux_sym_7604 (A 12 R) S) (u : aux_sym_9152 ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    aux_sym_9152 ℂ (A 18 R) a d := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨p⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨q⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨r⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) (complex_lem_138 b p q)).comp₂ (S := fun _ (a : α) (c : β) => aux_sym_9152 ℂ R a c)
  exact ((aux_sym_7314 b p r (j := 16) (S := fun x => ∃ c' : β, aux_sym_9152 ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (aux_sym_10488 (aux_sym_10768 b) 16) ⟨c, u, m⟩).2
    (((aux_sym_4293 a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem aux_sym_2917 (u : aux_sym_9152 ℂ R a c) (v : aux_sym_9152 ℂ R (a, c) d) : aux_sym_9152 ℂ (A 18 R) a d :=
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨p⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨q⟩
  complex_lem_357 b p q r (aux_lem_13039 (complex_lem_138 (aux_sym_5053 b 1) (aux_sym_5 (aux_sym_10768 b) _ 1) (aux_sym_5606 1 r)) ((aux_sym_7019 9 1 R).trans_le aux_le_lem_9120)) u (complex_lem_224 v (aux_sym_5606 1 le_rfl)) fun _ => aux_sym_4293 _
theorem aux_lem_26579 {f : α × β → γ} (h : aux_sym_7951 ℂ (A 8 R) f) (u : aux_sym_9152 ℂ R a c) : aux_sym_9152 ℂ (A 18 R) a (f (a, c)) := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨p⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨q⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨r⟩
  have := (aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) h).comp
  exact complex_lem_357 b p q r (S := fun x => x.2 = f x.1) (aux_sym_10488 (aux_sym_10768 b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem complex_lem_130 {a : σ → ℂ} {c : ℂ} (h : aux_sym_8586 R a c) : aux_sym_9152 ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨s⟩
  have := aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) (alg_hom_complex_of_mvpoly_lem b s d q)
  exact ((aux_sym_7314 b (complex_le_of_card_lem s) (aux_sym_5 (aux_sym_10768 b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[aux_sym_4014] ℂ) w.2 = 0) (aux_sym_10488 (aux_sym_10768 b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end aux_sym_4729.K.R
