module

public import Proofs.Topology.FilterExpLog10
public import Proofs.Matrix.MatrixTendstoEventuallyEq4
import Proofs.Matrix.MatrixTendstoEventuallyLe14
import Proofs.Matrix.MatrixOptionEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace aux_sym_340
section
theorem aux_le_lem_8747 (e : aux_sym_340 A) : 0 ≤ e.aux_sym_6549 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_lem_305 (e : aux_sym_340 A) (l) : ‖e.d l‖ ≤ e.aux_sym_6549 := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem aux_eq_lem_9183 (e : aux_sym_340 A) (e' : aux_sym_340 B) : (e.mul e').aux_sym_6549 = max e.aux_sym_6549 e'.aux_sym_6549 := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (norm_le_lem_305 e l).trans (le_max_left _ _),
    fun l => (norm_le_lem_305 e' l).trans (le_max_right _ _)⟩) ((aux_le_lem_8747 e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => norm_le_lem_305 (e.mul e') (.inl l)) (aux_le_lem_8747 _))
      (Real.iSup_le (fun l => norm_le_lem_305 (e.mul e') (.inr l)) (aux_le_lem_8747 _)))
theorem sum_le_lem_115 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, aux_sym_340 (A p)) : (aux_decl_151 e).aux_sym_6549 ≤ ∑ p, (e
    p).aux_sym_6549 := by
  have h0 : ∀ p, 0 ≤ (e p).aux_sym_6549 := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).aux_sym_6549 := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).aux_sym_6549) (fun p _ => h0 p) (mem_univ l.1))
theorem aux_eq_lem_4988 (e : aux_sym_340 A) {t : ℝ} (ht : 0 ≤ t) : (e.aux_sym_226 t).aux_sym_6549 = t * e.aux_sym_6549 := by
  simp only [aux_sym_6549, aux_sym_226, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem aux_eq_lem_6050 (e : aux_sym_340 A) : e.aux_sym_159.aux_sym_6549 = e.aux_sym_6549 := by simp [aux_sym_6549, aux_sym_159, aux_sym_4445,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem aux_lem_13041 (e : aux_sym_340 A) : e.AuxStruct3 e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem aux_lem_24180 (e : aux_sym_340 A) : e.Loc e :=
  Loc.aux_lem_25595 id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (aux_mem_lem_1741 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem aux_lem_2015 {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e.AuxStruct3 e') (h' : f.AuxStruct3 f') :
    (e.mul f).AuxStruct3 (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem aux_lem_10792 {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    aux_mem_lem_371 (aux_mem_lem_2655 hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (aux_mem_lem_2655 hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((sum_eq_lem_922 (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [aux_eq_lem_16271, aux_eq_lem_16271]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem aux_sym_7606.aux_sym_169 (e : aux_sym_340 A) : e.aux_sym_7606 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem aux_sym_7606.trans {e e' e'' : aux_sym_340 A} (h : e.aux_sym_7606 e') (h' : e'.aux_sym_7606 e'') : e.aux_sym_7606 e'' :=
    Relation.ReflTransGen.trans h h'
theorem aux_sym_7606.of_prod_lem {e e' : aux_sym_340 A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.aux_decl_350 z ≤ e'.aux_decl_350 fun l => r l (z (h l))) : e.aux_sym_7606 e' := by
  refine .single (aux_iff_lem_844.2 ⟨hn, Loc.aux_lem_25595 (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact prod_mem_of_finset_lem_12 _ fun l _ => AuxNs3781.aux_sym_208 (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem aux_sym_7606.aux_sym_254 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') (f : B → A) : (e.aux_sym_254 f).aux_sym_7606 (e'.aux_sym_254 f) :=
    h.lift (·.aux_sym_254 f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem aux_sym_7606.up {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).aux_sym_7606 (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [aux_eq_lem_4311] using hw ω x x' h1 h2⟩).trans (.single (aux_iff_lem_844.2 ⟨aux_lem_13041 _, Loc.aux_lem_25595 id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (aux_mem_lem_1741 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (aux_eq_lem_4311 e' c x).trans_le ((by linarith : e'.aux_decl_350 x + c ≤ e'.aux_decl_350 x + c').trans_eq
            (aux_eq_lem_4311 e' c' x).symm)⟩))
theorem aux_sym_7606.mul {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e.aux_sym_7606 e') (h' : f.aux_sym_7606 f') : (e.mul f).aux_sym_7606
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨aux_lem_2015 ho (aux_lem_13041 f), aux_lem_10792 hl
    (aux_lem_24180 f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨aux_lem_2015 (aux_lem_13041 e') ho, aux_lem_10792 (aux_lem_24180 e') hl⟩)
theorem aux_sym_7606.aux_sym_159 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') : e.aux_sym_159.aux_sym_7606 e'.aux_sym_159 := h.lift (·.aux_sym_159) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg aux_sym_4445 h).trans aux_eq_zero_lem_942) fun ⟨l', h⟩ => ⟨l', congrArg aux_sym_4445 h⟩, K,
      aux_mem_lem_2655 hK aux_sym_4445 id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem aux_sym_7606.aux_sym_226 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') {t : ℝ} (ht : 0 ≤ t) : (e.aux_sym_226 t).aux_sym_7606 (e'.aux_sym_226 t)
    := h.lift (·.aux_sym_226 t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      aux_mem_lem_2655 hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (aux_eq_lem_1246 e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (aux_eq_lem_1246 e₂ t x').symm)⟩

private theorem aux_lem_15411 (e : aux_sym_340 A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.aux_decl_350 x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = aux_sym_4076 (φ x = ω)) : e.AuxNs5089 := by
  refine ⟨.single (aux_iff_lem_844.2 ⟨fun l => .inl (hd l), Loc.aux_lem_25595 (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (aux_mem_lem_1741 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [aux_decl_350, aux_decl_189]⟩),
    .single (aux_iff_lem_844.2 ⟨fun _ => .inl rfl, Loc.aux_lem_25595 (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (aux_mem_lem_1741 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [aux_decl_350, aux_decl_189]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, aux_decl_189])]
  · rw [hz () (by simp [hd, aux_decl_189])]

theorem aux_lem_23116 : ((aux_decl_189 A).mul (aux_decl_189 B)).AuxNs5089 := aux_lem_15411 _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [aux_decl_350]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, aux_decl_189])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = aux_sym_4076 ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, aux_decl_189, aux_sym_4076, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem aux_lem_26373 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (aux_decl_151 fun p => aux_decl_189 (A p)).AuxNs5089 := aux_lem_15411 _ (fun _ => rfl) (fun _ => by simp [aux_decl_350, aux_decl_151,
             aux_decl_189])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = aux_sym_4076 ((fun p => x ⟨p, ()⟩) = ω); simp only [aux_decl_151, aux_decl_189, aux_sym_4076, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem aux_lem_32325 : (aux_decl_189 A).aux_sym_159.AuxNs5089 := aux_lem_15411 _ (fun _ => aux_eq_zero_lem_942) (fun _ => by
    simp [aux_decl_350, aux_sym_159, aux_decl_189]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem aux_lem_32437 (t : ℝ) : ((aux_decl_189 A).aux_sym_226 t).AuxNs5089 := aux_lem_15411 _ (fun _ => smul_zero t)
    (fun _ => by simp [aux_decl_350, aux_sym_226, aux_decl_189])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end aux_sym_340

theorem aux_lem_9262 {s : ℝ} {t t' u u' : aux_sym_340 A} (h : t.aux_sym_7606 t') (h' : u.aux_sym_7606 u') : (aux_sym_352 s t u).aux_sym_7606
    (aux_sym_352 s t' u') := (aux_lem_6026 h h' _).up _
theorem of_matrix_lem_235 {s : ℝ} {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (h : ∀ k, (b k).aux_sym_7606 (b' k))
    (h' : ∀ i, (a i).aux_sym_7606 (a' i)) (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).aux_sym_7606 (aux_sym_5631 s b' a' m) :=
        (aux_lem_6026 (aux_sym_340.aux_lem_32173 h) (aux_sym_340.aux_lem_32173 h') _).up _
theorem eq_of_matrix_lem_353 (e : B ≃ A) (s G : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s (fun k => (b k).aux_sym_254 e) (fun i => (a i).aux_sym_254 e) m).ex F G = (aux_sym_5631 s b a m).ex F G
        := by
  unfold aux_sym_5631
  rw [Fintype.card_congr e]
  congr 2
  refine eq_of_sum_lem_22 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem aux_eq_lem_8255 (s G : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_5631 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (aux_sym_352 s t u).ex F G := by
  convert aux_sym_10314.aux_eq_lem_6537 F G (matrix_lem_76 (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (matrix_lem_73 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem aux_eq_lem_7942 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (aux_sym_352 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → AuxNs119 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (aux_sym_10314.aux_sym_303 A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.aux_sym_9435 y = s := by
    rw [aux_eq_lem_2359 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), dist_eq_lem_102]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (aux_sym_10314.aux_sym_303 A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [aux_sym_352, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_6537 F G (b := aux_sym_10314.aux_sym_303 A y), aux_sym_10314.exp_eq_lem_79 F G h0, aux_sym_10314.log_card_eq_lem_10,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [aux_eq_lem_432]; simp [aux_sym_340.aux_decl_350, aux_sym_340.aux_decl_189, aux_sym_10314.aux_sym_303, aux_sym_10314.aux_decl_350]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem of_matrix_lem_246 (hF : F.AuxNs5223) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340
    A)
    (m : Matrix κ ι ℚ) : (aux_sym_5631 (t * s) (fun k => (b k).aux_sym_226 t) (fun i => (a i).aux_sym_226 t) m).ex F
        (t * G) =
      (aux_sym_5631 s b a m).ex F G := by
  rw [← aux_sym_10314.aux_eq_lem_1475 F hF (aux_sym_5631 s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : AuxNs119) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (aux_sym_5631 s b a m).aux_sym_5931 y w c = (aux_sym_5631 s b a m).aux_sym_5931 y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : AuxNs119) + !₂[0, t * s] = t • ((0 : AuxNs119) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem aux_eq_lem_1897 (a : ι → aux_sym_340 A) : (aux_sym_340.aux_sym_7739 a).aux_sym_159 = aux_sym_340.aux_sym_7739 fun i => (a i).aux_sym_159 := by
  simp only [aux_sym_340.aux_sym_7739, aux_sym_340.aux_sym_159]; congr 1; funext o; cases o <;> simp [aux_sym_340.aux_eq_zero_lem_942]
theorem matrix_lem_17 {F F' : Flat} (h : AuxNs563 F F') (s G : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A)
    (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).ex F' G =
      (aux_sym_5631 s (fun i => (a i).aux_sym_159) (fun k => (b k).aux_sym_159) m.transpose).ex F G := by
  unfold aux_sym_5631
  rw [aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_2750 h, aux_eq_lem_10129, aux_eq_lem_1897, aux_eq_lem_1897, aux_eq_lem_13785, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem sum_le_of_matrix_lem_9 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).aux_sym_6549 ≤ R) (ha : ∀ i, (a i).aux_sym_6549 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (aux_sym_5631 s b a m).ex F G ≤ ∑ k, ∑ i, (aux_sym_352 s (b k) (a i)).ex F G := sum_le_of_matrix_norm_lem_2 F b a hs
        m hR (fun k l => (aux_sym_340.norm_le_lem_305 _ l).trans (hb k))
    (fun i l => (aux_sym_340.norm_le_lem_305 _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem exists_of_eventually_filter_lem_4 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (t : R → ∀
    σ, aux_sym_340 (𝒜 σ))
    (hu : AuxNs641 (𝒰 : Filter S) u) (ht : AuxNs641 (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (aux_sym_352 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : aux_sym_9784 C R, AuxNs1708 F 𝒰 s u t r ∧ r.AuxNs4561 := by
  refine MatrixTendstoNs.aux_exists_lem_450 hs hu ht
    (fun b a m => (aux_sym_10758 𝒰 fun σ => (MatrixTendstoNs.aux_sym_8607 s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := MatrixTendstoNs.eventually_le_of_matrix_lem hs hu ht hb b a m
  have h := tendsto_nhds_lem_109 𝒰 hB
  unfold MatrixTendstoNs.AuxNs6770
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => aux_sym_10314.aux_le_lem_863 F s _))]

theorem AuxNs1708.aux_sym_62 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r :
    aux_sym_9784 C R}
    (h : AuxNs1708 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (aux_sym_352 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.aux_sym_62 ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : aux_sym_340 A), e.up 0 = e := fun e => by cases e; simp [aux_sym_340.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, aux_eq_lem_8255] at this
  exact this

theorem AuxNs1708.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t t' : R → ∀
    σ, aux_sym_340 (𝒜 σ)}
    {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : AuxNs1708 F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact aux_sym_10314.aux_eq_lem_6537 F s (of_matrix_lem_235 (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (of_matrix_lem_235 (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.aux_decl_402 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem AuxNs1708.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r :
    aux_sym_9784 C R}
    (h : AuxNs1708 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    AuxNs1708 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.aux_decl_402 f) (Tag.aux_decl_402 g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem AuxNs1708.aux_sym_159 {F F' : Flat} (hm : AuxNs563 F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜
    σ)}
    {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) :
    AuxNs1708 F' 𝒰 s (fun k σ => (t k σ).aux_sym_159) (fun c σ => (u c σ).aux_sym_159) r.aux_sym_159 := by
  intro ι κ _ _ b a m
  rw [AuxNs1445.matrix_eq_lem_252]
  refine (h (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose).congr fun σ => ?_
  rw [matrix_lem_17 hm]
  simp [Tag.aux_sym_191, MatrixNs2.aux_eq_lem_14048, aux_sym_340.aux_eq_lem_236, mul_neg]

end aux_sym_4249.AuxNs65
