import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs4441
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 Matrix MvPolynomial AuxNs924 K
open AuxNs6498 (aux_sym_10430 aux_sym_79)
open K.P (aux_le_lem_2368 aux_sym_105)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def AuxNs297 (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem complex_lem_202 {α β : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] {a : α} {b : β} (h : aux_sym_9152 ℂ R a b) (l : R ≤ R') : aux_sym_9152 ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨aux_sym_2248 h.1 l, h.2⟩

theorem aux_le_lem_2187 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem complex_lem_383 {α : Type} [AuxNs165 ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : aux_sym_9152 ℂ R a w) (i : κ) : aux_sym_9152 ℂ R a (w i) := fun _ => h (i, ())
theorem complex_lem_113 {α : Type} [AuxNs165 ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, aux_sym_9152 ℂ R a (u i)) (h' : ∀ i, aux_sym_9152 ℂ R a (v i)) :
    aux_sym_9152 ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aux_decl_348 [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : complexDef_498 F) (b : aux_sym_6058 R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (aux_sym_6544 : Fintype.card κ' ≤ R) (aux_sym_1186 : n ≤ R) (aux_sym_9071 : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : AuxNs30 R P) (p' : AuxNs30 R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : aux_sym_9152 ℂ R' w w') (h' : aux_sym_9152 ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : aux_sym_9152 ℂ (F R') w c := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ') 0 := ⟨aux_sym_6544⟩
  have : aux_sym_2733 (aux_sym_4813 b) n 0 := ⟨aux_sym_1186⟩
  have : aux_sym_2733 (aux_sym_4813 b) k 0 := ⟨aux_sym_9071⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 b) p
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 b) p'
  have q : aux_sym_7951 ℂ ((aux_sym_4813 b).aux_sym_326 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := aux_sym_68 (aux_sym_4813 b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((aux_le_lem_2368 1 R).trans l)) ((aux_le_lem_3231 b _).trans l) ((aux_le_lem_3231 b _).trans l) w (w', δ) c (Sum.rec h h')
    (aux_lem_9572 (K.P.mono q ((aux_le_lem_1210 b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : aux_sym_6058 R) (aux_sym_6544 : Fintype.card κ' ≤ R) (aux_sym_1186 : Fintype.card ρ ≤ R) (aux_sym_9071 : Fintype.card ρ' ≤ R) (g : aux_sym_7604 R G) (y : aux_sym_7604 R Y)
include b aux_sym_6544 aux_sym_1186 aux_sym_9071 g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aux_sym_110 (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ AuxNs297 ι w p.1 ∧ AuxNs297 ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ AuxNs297 ι w p.1 ∧ AuxNs297 ι' w' p.2}.Countable) : aux_sym_9152 ℂ (A 3 R) w w' := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ') 0 := ⟨aux_sym_6544⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card ρ) 0 := ⟨aux_sym_1186⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card ρ') 0 := ⟨aux_sym_9071⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) g).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) y).comp
  have d : aux_sym_7604 (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ AuxNs297 ι q.1 p.1 ∧ AuxNs297 ι' q.2 p.2 := by
    unfold AuxNs297
    exact aux_lem_3209 b
  exact ((AuxNs366.aux_lem_6471 _ _ (A 1 R) (le_trans b (aux_le_lem_2368 1 R)) (aux_le_lem_3231 b _) (aux_le_lem_3231 b _) _ d () w w' h).2 c).1

theorem aux_sym_5242 {θ : ρ' → ℂ} (aux_sym_6713 : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ AuxNs297 ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → AuxNs297 ι' w (s • θ) → w = w') : auxDef_6426 ℂ (A 4 R) w' := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ') 0 := ⟨aux_sym_6544⟩
  obtain ⟨p, aux_sym_6713⟩ := aux_sym_6713
  refine AuxNs366.aux_sym_8548.1 (Empty → ℂ) _ (A 3 R) (le_trans b (aux_le_lem_2368 3 R)) ((aux_le_lem_3231 b _).trans (aux_le_lem_2187 (by omega) R))
    ((aux_le_lem_3231 b _).trans (aux_le_lem_2187 (by omega) R)) 0 w' (fun j => j.1.elim) (aux_sym_110 b aux_sym_6544 aux_sym_1186 aux_sym_9071 g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, aux_sym_6713, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {f : T.R}
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.aux_lem_13039 h.2.2.2.2.2 l⟩
theorem aux_lem_33281 (h : aux_sym_7035 m R) (l : R ≤ R') : aux_sym_7035 m R' := ⟨aux_lem_8788 h.1 l, fun I => (h.2 I).imp fun _ k => ⟨aux_sym_2248 k.1 l, k.2⟩⟩
theorem aux_sym_7434 (h : AuxNs367 m R f) (l : R ≤ R') : AuxNs367 m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨aux_sym_2248 k.1 l, k.2⟩, h.2.2.2⟩
theorem aux_sym_1812 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.aux_sym_2867 g⁻¹ f, inv_smul_smul]
theorem eq_of_complex_lem_809 (m : T.aux_sym_6412) (t : ℂˣ) (x : T.X) (i : m.κ) : aux_sym_6799 m (t • x) i = t * aux_sym_6799 m x i := (m.aux_sym_7014 i t x).trans (by rw [pow_one, aux_sym_6799])
theorem aux_decl_375 (m : T.aux_sym_6412) (x : T.X) : ∃ I, aux_sym_6799 m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.aux_sym_8220 x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem aux_sym_2804 {x : T.X} {l : m.κ} (h : aux_sym_6799 m x l ≠ 0) : aux_sym_6799 m ((Units.mk0 _ h)⁻¹ • x) = fun i => aux_sym_6799 m x i / aux_sym_6799 m x l :=
  funext fun i => by rw [eq_of_complex_lem_809, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem aux_sym_4764 {x : T.X} {l : m.κ} (t : ℂˣ) (h : aux_sym_6799 m x l = 1) : aux_sym_6799 m x = fun i => aux_sym_6799 m (t • x) i / aux_sym_6799 m (t • x) l :=
  funext fun i => by rw [eq_of_complex_lem_809, eq_of_complex_lem_809, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem aux_lem_33271 (h : aux_sym_5458 m R f) : ∃ P : MvPolynomial m.κ ℂ, AuxNs30 R P ∧ ∀ x, T.ev x f = eval (aux_sym_6799 m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap aux_sym_4014 ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.aux_sym_2284 _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem aux_sym_1032 {x x' : T.X} (h : aux_sym_6799 m x' = aux_sym_6799 m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem aux_sym_379 {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, aux_sym_6799 m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, AuxNs297 ι (aux_sym_6799 m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → AuxNs297 ι (aux_sym_6799 m x) (s • θ x') → ∃ t : ℂˣ, aux_sym_6799 m (t • x) = aux_sym_6799 m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := aux_decl_375 m x
  obtain ⟨I', aux_sym_7635, -⟩ := aux_decl_375 m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, aux_sym_6799 m x' i = s x' * μ ^ (a + 1) / s x * aux_sym_6799 m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ aux_sym_7635)), funext fun i => (eq_of_complex_lem_809 ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : AuxStruct114 F)
include g
theorem aux_sym_624 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (aux_le_lem_2187 h x).trans (g.le x)
theorem aux_decl_371 (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ aux_sym_8270 F R := Function.monotone_iterate_of_id_le (aux_sym_624 g 0) h R

theorem aux_sym_226 (r1 : complexDef_498 F) (de : auxDef_13631 F) (can : T.complexDef_576) (h : aux_sym_7035 m R) (h' : aux_sym_7035 m' R) {ξ : T.X} (ge : AuxStruct27 ξ) (γ : T.G)
    (aux_sym_638 : ∀ l, aux_sym_6799 m' (γ • ξ) l ≠ 0 → aux_sym_9152 ℂ R (aux_sym_6799 m ξ) fun i => aux_sym_6799 m' (γ • ξ) i / aux_sym_6799 m' (γ • ξ) l) (j : m'.κ) :
    aux_sym_9152 ℂ (F (F (F R))) (aux_sym_6799 m ξ) (aux_sym_6799 m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, aux_sym_3336⟩ := aux_decl_375 m ξ
  obtain ⟨I', aux_sym_7635, aux_sym_7167⟩ := aux_decl_375 m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have aux_sym_6249 : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.aux_sym_1453 _).2 ⟨1, _, _, m.aux_sym_7014 (I b.succ), m.aux_sym_7014 (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.aux_sym_1453 _).2 ⟨1, _, _, m'.aux_sym_7014 (I' b.succ), m'.aux_sym_7014 (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.aux_sym_1453 _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.aux_sym_7014 (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.aux_sym_7014 (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = aux_sym_6799 m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.aux_sym_10069 t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, aux_sym_6799]
  have e2 : T.ev (γ • ξ) (m'.J I') = aux_sym_6799 m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.aux_sym_10069 u) := by
    rw [← aux_sym_1812, ← he, ← aux_sym_6249, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, aux_sym_6249, aux_sym_6249], map_mul, map_pow, aux_sym_6249,
      map_mul, map_pow, he, aux_sym_1812, aux_sym_6799]
  obtain ⟨P, p1, p2⟩ := aux_lem_33271 (h.2 I)
  obtain ⟨P', aux_sym_1323, aux_sym_1492⟩ := aux_lem_33271 (h'.2 I')
  have aux_sym_7858 := (aux_sym_1492 _).symm.trans (AuxNs64.P.aux_lem_23440 I' (Units.mk0 _ aux_sym_7635)⁻¹ (γ • ξ))
  rw [aux_sym_2804 aux_sym_7635, Units.val_inv_eq_inv_val, Units.val_mk0] at aux_sym_7858
  have l1 : R ≤ F R := aux_sym_624 g 0 R
  have aux_sym_1247 : F R ≤ F (F R) := aux_sym_624 g 0 _
  have d := de T m (F R) (aux_lem_8788 h.1 l1) ξ e t u ge he (complex_lem_113
    (fun b' => complex_lem_202 (aux_lem_21178 b h.1.2.1 (aux_sym_10128 (aux_sym_105 b) (I b'.succ)) (aux_sym_10128 (aux_sym_105 b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (aux_sym_624 g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, aux_sym_1812, aux_sym_1812]; exact complex_lem_383 (complex_lem_202 (aux_sym_638 _ aux_sym_7635) l1) (I' b'.succ))
  have v0 : e (T.aux_sym_10069 t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ aux_sym_3336)
  refine aux_decl_348 r1 b ((aux_sym_624 g 1 R).trans aux_sym_1247) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 aux_sym_1323 (complex_lem_202 (aux_sym_638 _ aux_sym_7635) (l1.trans aux_sym_1247)) d (I 0) j
    (mul_ne_zero (aux_sym_7858.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero aux_sym_7635)) aux_sym_7167)) (pow_ne_zero _ i0)) ?_
  simp only [aux_sym_7858, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem aux_lem_12298 (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (β * α) y = aux_sym_79 β (aux_sym_79 α y) := by
  rw [aux_sym_79, aux_sym_79, aux_sym_79, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem aux_lem_7875 (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (D' := D) 1 y = y := by simp [aux_sym_79]
theorem aux_lem_4254 (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (aux_lem_12298 y) (h'.2 _ (h.2 y k))⟩
theorem aux_decl_78 (h : D.Hom D' α) : aux_sym_3340 D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : aux_sym_5898 D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : aux_sym_5898 D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.aux_decl_364 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem aux_sym_1139 {T : aux_sym_6157} (o : AuxNs895 T D) {d : ℕ} (h : aux_sym_10430 D D' d α) {y : aux_sym_3583 D'.n ℝ} (k : y ∈ D'.X) : ∃ x, aux_sym_79 α (o.pr x) = y := by
  obtain ⟨-, -, β, aux_sym_8407, -, aux_sym_6691, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (aux_sym_8407.2 y k)
  exact ⟨x, by rw [e]; exact (aux_lem_12298 y).symm.trans (aux_sym_6691 ▸ aux_lem_7875 y)⟩
theorem eq_of_complex_lem_347 {T : aux_sym_6157} (o : AuxNs895 T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev aux_sym_1531 : AuxStruct54 := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem aux_sym_5911 (b : aux_sym_6058 R) : aux_sym_2788 aux_sym_1531 R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : aux_sym_10109}
theorem aux_sym_283 (N : AuxNs3439 F S) {D : AuxStruct54} {M : ℕ} {y : aux_sym_3583 D.n ℝ} (s : aux_sym_2788 D R) (l : AuxNs34 M R) (c : D.aux_sym_3590 y) (a : auxDef_6426 ℝ R y) :
    ∃ G : (Fin ((S.C aux_sym_1531).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, aux_sym_7604 (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : aux_sym_3583 aux_sym_1531.n ℝ, aux_sym_4062 (0 : Matrix (Fin D.n) (Fin aux_sym_1531.n) ℚ) *ᵥ u + y = y := fun u => by simp [aux_sym_4062]
  refine ⟨_, N.aux_sym_8744 aux_sym_1531 D 0 y M M R (aux_sym_5911 s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn aux_sym_1531.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem aux_lem_16093 (g : AuxStruct114 F) (N : AuxNs3439 F S) : auxDef_12263 (aux_sym_8270 F) S := fun D M R y s l c a i j => by
  have b : aux_sym_6058 (F R) := le_trans s.1 (aux_sym_624 g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact aux_sym_738 ((aux_sym_105 b).trans (aux_decl_371 g 1))
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_sym_283 N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine aux_sym_8505 (aux_sym_5242 b n ((Fintype.card_fin _).trans_le (N.nm aux_sym_1531 M R (aux_sym_5911 s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 aux_sym_8244
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ aux_sym_3055 r => funext fun k => ?_) (i, ())) ((aux_sym_624 g 4 _).trans (aux_decl_371 g 2))
  have := r () k j
  simp only [aux_sym_3055, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem aux_sym_1427 (g : AuxStruct114 F) (N : AuxNs3439 F S) (r1 : complexDef_498 F) (no : auxDef_4192 F) (en : complexDef_352 F) (de : auxDef_13631 F) : auxDef_5151 (aux_sym_8270 F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.aux_sym_7313
  obtain ⟨ι, v1, v2⟩ := aux_sym_379 (θ := fun x => (S.C D').θ M (aux_sym_79 α (o.pr x))) e v
  have l1 : R ≤ F R := aux_sym_624 g 0 R
  have b : aux_sym_6058 (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', aux_sym_5988, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.aux_sym_7313
    obtain ⟨ι', aux_sym_3055, aux_sym_2416⟩ := aux_sym_379 (θ := fun x => (S.C D'').θ M' (aux_sym_79 β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', aux_sym_8407, -, aux_sym_6691, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := aux_lem_4254 aux_sym_8407 (eq ▸ aux_lem_4254 k hk'.2.1)
      rwa [Matrix.mul_assoc, aux_sym_6691, Matrix.mul_one] at this
    have mv : ∀ x, aux_sym_4062 η *ᵥ aux_sym_79 α (o.pr x) + 0 = aux_sym_79 β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← aux_lem_12298, ← eq, aux_lem_12298]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have aux_sym_1247 : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (aux_sym_624 g 0) j R
    refine aux_sym_7434 ((en T m (F^[5] R) (aux_lem_8788 ms.1 (aux_sym_1247 5)) _).1 ξ ge ?_) (aux_decl_371 g 6)
    rw [aux_sym_1812]
    refine aux_sym_226 g r1 de o.can.1 (aux_lem_33281 ms (aux_sym_1247 2)) (aux_lem_33281 ms' (aux_sym_1247 2)) ge γ (fun l aux_sym_7933 => complex_lem_202
      (aux_sym_110 b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' aux_sym_5988).r)
        (N.aux_sym_8744 D' D'' η 0 M M' R s' s'' lv aux_sym_5988 sq (fun _ => aux_sym_738 (aux_sym_105 s'.1)) (aux_decl_78 ho)) (aux_lem_8788 ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, aux_sym_2804 aux_sym_7933⟩, div_self aux_sym_7933, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => aux_sym_6799 m' (γ • δ • ξ) i / aux_sym_6799 m' (γ • δ • ξ) l).mono ?_)) (aux_sym_624 g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := aux_sym_3055 ((Units.mk0 _ aux_sym_7933)⁻¹ • γ • ξ)
      rw [aux_sym_2804 aux_sym_7933, eq_of_complex_lem_347, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := aux_sym_1139 o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := aux_sym_2416 x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := aux_sym_1032 ht.symm
      refine ⟨δ, ((aux_sym_4764 t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.aux_sym_1126, T.aux_sym_1126, eq_of_complex_lem_809, eq_of_complex_lem_809, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := aux_sym_1139 o hk c.1
    obtain ⟨I, i0, -⟩ := aux_decl_375 m x
    obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_sym_283 N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [eq_of_complex_lem_347], fun j => aux_sym_8505 (aux_sym_5242 b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm aux_sym_1531 M R (aux_sym_5911 s'.1) lv).r) n g1 (aux_lem_8788 ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 aux_sym_8244
      ⟨⟨_, rfl⟩, (congrFun (aux_sym_2804 i0) _).trans (div_self i0), by simpa only [eq_of_complex_lem_347] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((aux_sym_624 g 4 _).trans (aux_decl_371 g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [aux_sym_2804 i0, aux_sym_4764 t x1, ht]

end aux_sym_4729.M.AuxNs4441
