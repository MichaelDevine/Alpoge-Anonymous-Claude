module

public import Proofs.Topology.FilterExpLog
public import Proofs.Matrix.MatrixTendstoEventuallyEq2
import Proofs.Matrix.MatrixTendstoEventuallyLe6
import Proofs.Matrix.MatrixEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace aux_sym_340
section
set_option linter.unusedSectionVars false
theorem aux_le_lem_8747 (e : aux_sym_340 A) : 0 ≤ e.aux_sym_6549 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_lem_305 (e : aux_sym_340 A) (l) : ‖e.d l‖ ≤ e.aux_sym_6549 :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem aux_eq_lem_9183 (e : aux_sym_340 A) (e' : aux_sym_340 B) : (e.mul e').aux_sym_6549 = max e.aux_sym_6549 e'.aux_sym_6549 := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.aux_le_lem_8747)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_le_lem_305 l), le_max_of_le_right (e'.norm_le_lem_305 l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_lem_305 (.inl l)) (aux_le_lem_8747 _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_lem_305 (.inr l)) (aux_le_lem_8747 _)
theorem sum_le_lem_115 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, aux_sym_340 (A p)) : (aux_decl_151 e).aux_sym_6549 ≤ ∑ p, (e p).aux_sym_6549 := by
  have h0 (p) : 0 ≤ (e p).aux_sym_6549 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem aux_eq_lem_4988 (e : aux_sym_340 A) {t : ℝ} (ht : 0 ≤ t) : (e.aux_sym_226 t).aux_sym_6549 = t * e.aux_sym_6549 :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem aux_eq_lem_6050 (e : aux_sym_340 A) : e.aux_sym_159.aux_sym_6549 = e.aux_sym_6549 :=
  iSup_congr fun l => show ‖aux_sym_4445 (e.d l)‖ = ‖e.d l‖ by simp [aux_sym_4445, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem aux_sym_7606.aux_sym_169 (e : aux_sym_340 A) : e.aux_sym_7606 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem aux_sym_7606.trans {e e' e'' : aux_sym_340 A} (h : e.aux_sym_7606 e') (h' : e'.aux_sym_7606 e'') : e.aux_sym_7606 e'' := Relation.ReflTransGen.trans h h'
theorem aux_sym_7606.of_prod_lem {e e' : aux_sym_340 A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.aux_decl_350 z ≤ e'.aux_decl_350 fun l => r l (z (h l))) : e.aux_sym_7606 e' :=
  (Loc.aux_lem_25595 _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prod_mem_of_finset_lem_12 _ fun l _ => AuxNs3781.aux_sym_208 (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).aux_sym_4418 hn
theorem aux_sym_7606.aux_sym_254 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') (f : B → A) : (e.aux_sym_254 f).aux_sym_7606 (e'.aux_sym_254 f) :=
  h.lift (aux_sym_340.aux_sym_254 · f) fun _ _ ho hl => ⟨ho, hl.aux_sym_254 f⟩
theorem aux_sym_7606.up {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).aux_sym_7606 (e'.up c') :=
  (h.lift (aux_sym_340.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.aux_sym_169 e').up hc).aux_sym_4418 (AuxStruct3.aux_sym_169 e'))
theorem aux_sym_7606.mul {e e' : aux_sym_340 A} {f f' : aux_sym_340 B} (h : e.aux_sym_7606 e') (h' : f.aux_sym_7606 f') : (e.mul f).aux_sym_7606 (e'.mul f') :=
  (h.lift (aux_sym_340.mul · f) fun _ _ ho hl => ⟨ho.mul (AuxStruct3.aux_sym_169 f), hl.mul (Loc.aux_sym_169 f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(AuxStruct3.aux_sym_169 e').mul ho, (Loc.aux_sym_169 e').mul hl⟩)
theorem aux_sym_7606.aux_sym_159 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') : e.aux_sym_159.aux_sym_7606 e'.aux_sym_159 :=
  h.lift aux_sym_340.aux_sym_159 fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg aux_sym_4445 h).trans aux_eq_zero_lem_942)
    fun ⟨l', h⟩ => ⟨l', congrArg aux_sym_4445 h⟩, hl.aux_sym_159⟩
theorem aux_sym_7606.aux_sym_226 {e e' : aux_sym_340 A} (h : e.aux_sym_7606 e') {t : ℝ} (ht : 0 ≤ t) : (e.aux_sym_226 t).aux_sym_7606 (e'.aux_sym_226 t) :=
  h.lift (aux_sym_340.aux_sym_226 · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.aux_sym_226 ht⟩

private theorem aux_lem_15411 (e : aux_sym_340 A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.aux_decl_350 x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = aux_sym_4076 (φ x = ω)) : e.AuxNs5089 := by
  have hp (ω : A) (z) : (aux_decl_189 A).T ω z = aux_sym_4076 (z () = ω) := (aux_eq_lem_3408 1).trans (mul_one _)
  have hp' (z) : (aux_decl_189 A).aux_decl_350 z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.aux_lem_25595 (e' := aux_decl_189 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (aux_mem_lem_1741 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).aux_sym_4418 fun l => Or.inl (hd l)
  · exact (Loc.aux_lem_25595 (e := aux_decl_189 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (aux_mem_lem_1741 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).aux_sym_4418 fun _ => Or.inl rfl

theorem aux_lem_23116 : ((aux_decl_189 A).mul (aux_decl_189 B)).AuxNs5089 := by
  refine aux_lem_15411 _ (by rintro (l | l) <;> rfl) (fun x => (aux_eq_lem_16271 ..).trans (by simp [aux_decl_350, aux_decl_189]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (aux_eq_lem_3408 1) (aux_eq_lem_3408 1)).trans ?_
  rw [mul_one, mul_one, ← aux_eq_lem_3210]
  exact congrArg aux_sym_4076 (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem aux_lem_26373 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (aux_decl_151 fun p => aux_decl_189 (A p)).AuxNs5089 := by
  refine aux_lem_15411 _ (fun _ => rfl) (fun x => (sum_eq_lem_795 ..).trans (by simp [aux_decl_350, aux_decl_189]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (aux_eq_lem_3408 1).trans (mul_one _)).trans ((prod_eq_lem_11 _).symm.trans ?_)
  exact congrArg aux_sym_4076 (propext funext_iff.symm)
theorem aux_lem_32325 : (aux_decl_189 A).aux_sym_159.AuxNs5089 :=
  aux_lem_15411 _ (fun _ => aux_eq_zero_lem_942) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (aux_eq_lem_3408 1).trans (mul_one _)
theorem aux_lem_32437 (t : ℝ) : ((aux_decl_189 A).aux_sym_226 t).AuxNs5089 :=
  aux_lem_15411 _ (fun _ => smul_zero t) (fun _ => (aux_eq_lem_1246 ..).trans (by simp [aux_decl_350, aux_decl_189]))
    (Equiv.funUnique Unit A) fun _ _ => (aux_eq_lem_3408 1).trans (mul_one _)
end
end aux_sym_340

theorem aux_lem_9262 {s : ℝ} {t t' u u' : aux_sym_340 A} (h : t.aux_sym_7606 t') (h' : u.aux_sym_7606 u') : (aux_sym_352 s t u).aux_sym_7606 (aux_sym_352 s t' u') :=
  (aux_lem_6026 h h' _).up _
theorem of_matrix_lem_235 {s : ℝ} {b b' : κ → aux_sym_340 A} {a a' : ι → aux_sym_340 A} (h : ∀ k, (b k).aux_sym_7606 (b' k))
    (h' : ∀ i, (a i).aux_sym_7606 (a' i)) (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).aux_sym_7606 (aux_sym_5631 s b' a' m) :=
  (aux_lem_6026 (aux_sym_340.aux_lem_32173 h) (aux_sym_340.aux_lem_32173 h') _).up _
theorem eq_of_matrix_lem_353 (e : B ≃ A) (s G : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) :
    (aux_sym_5631 s (fun k => (b k).aux_sym_254 e) (fun i => (a i).aux_sym_254 e) m).ex F G = (aux_sym_5631 s b a m).ex F G := by
  classical
  refine congrArg (aux_sym_10314.ex F G) (congrArg₂ aux_sym_10314.up ?_ (by rw [Fintype.card_congr e]))
  refine eq_of_sum_lem_22 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem aux_eq_lem_8255 (s G : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_5631 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (aux_sym_352 s t u).ex F G := by
  refine aux_sym_10314.aux_eq_lem_6537 F G ?_ ?_
  · convert matrix_lem_76 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert matrix_lem_73 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem aux_eq_lem_7942 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (aux_sym_352 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → AuxNs119 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (aux_sym_10314.aux_sym_303 A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (aux_sym_10314.aux_sym_303 A y).aux_decl_350 z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (aux_sym_307 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A) k).aux_decl_350 z = 0 :=
    (aux_eq_lem_432 ..).trans (by simp [aux_sym_340.aux_decl_350, aux_sym_340.aux_decl_189])
  have h0 : (aux_sym_10314.aux_sym_303 A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.aux_sym_9435 y = s := by
    rw [aux_eq_lem_2359 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), dist_eq_lem_102]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [aux_sym_352, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_6537 F G (b := aux_sym_10314.aux_sym_303 A y), aux_sym_10314.ex, ite_eq_right h0, aux_sym_10314.log_card_eq_lem_10, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem of_matrix_lem_246 (hF : F.AuxNs5223) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A)
    (m : Matrix κ ι ℚ) : (aux_sym_5631 (t * s) (fun k => (b k).aux_sym_226 t) (fun i => (a i).aux_sym_226 t) m).ex F (t * G) =
      (aux_sym_5631 s b a m).ex F G := by
  refine Eq.trans (congrArg (aux_sym_10314.ex F (t * G)) ?_) (aux_sym_10314.aux_eq_lem_1475 F hF (aux_sym_5631 s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (aux_sym_5631 s b a m).aux_sym_5931 y w c = (aux_sym_5631 s b a m).aux_sym_5931 y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : AuxNs119) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem aux_eq_lem_1897 (a : ι → aux_sym_340 A) : (aux_sym_340.aux_sym_7739 a).aux_sym_159 = aux_sym_340.aux_sym_7739 fun i => (a i).aux_sym_159 := by
  simp only [aux_sym_340.aux_sym_159, aux_sym_340.aux_sym_7739]
  congr 1
  funext o
  cases o
  exacts [aux_sym_340.aux_eq_zero_lem_942, rfl]
theorem matrix_lem_17 {F F' : Flat} (h : AuxNs563 F F') (s G : ℝ) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A)
    (m : Matrix κ ι ℚ) : (aux_sym_5631 s b a m).ex F' G =
      (aux_sym_5631 s (fun i => (a i).aux_sym_159) (fun k => (b k).aux_sym_159) m.transpose).ex F G := by
  classical
  rw [aux_sym_5631, aux_sym_5631, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_2750 h, aux_eq_lem_10129, aux_eq_lem_13785, neg_neg, aux_eq_lem_1897, aux_eq_lem_1897]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem sum_le_of_matrix_lem_9 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).aux_sym_6549 ≤ R) (ha : ∀ i, (a i).aux_sym_6549 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (aux_sym_5631 s b a m).ex F G ≤ ∑ k, ∑ i, (aux_sym_352 s (b k) (a i)).ex F G :=
  sum_le_of_matrix_norm_lem_2 F b a hs m hR (fun k l => ((b k).norm_le_lem_305 l).trans (hb k))
    (fun i l => ((a i).norm_le_lem_305 l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem exists_of_eventually_filter_lem_4 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (t : R → ∀ σ, aux_sym_340 (𝒜 σ))
    (hu : AuxNs641 (𝒰 : Filter S) u) (ht : AuxNs641 (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (aux_sym_352 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : aux_sym_9784 C R, AuxNs1708 F 𝒰 s u t r ∧ r.AuxNs4561 := by
  refine MatrixTendstoNs.aux_exists_lem_450 hs hu ht (fun b a m => (aux_sym_10758 𝒰 fun σ => (MatrixTendstoNs.aux_sym_8607 s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := MatrixTendstoNs.eventually_le_of_matrix_lem hs hu ht hb b a m
  have h := tendsto_nhds_lem_109 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => aux_sym_10314.aux_le_lem_863 ..)]

theorem AuxNs1708.aux_sym_62 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r : aux_sym_9784 C R}
    (h : AuxNs1708 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (aux_sym_352 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.aux_sym_62 ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [aux_eq_lem_8255, exp_eq_lem_113]

theorem AuxNs1708.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t t' : R → ∀ σ, aux_sym_340 (𝒜 σ)}
    {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : AuxNs1708 F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact aux_sym_10314.aux_eq_lem_6537 F s (of_matrix_lem_235 (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (of_matrix_lem_235 (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.aux_decl_402 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem AuxNs1708.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r : aux_sym_9784 C R}
    (h : AuxNs1708 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    AuxNs1708 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.aux_decl_402 f) (Tag.aux_decl_402 g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem AuxNs1708.aux_sym_159 {F F' : Flat} (hm : AuxNs563 F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, aux_sym_340 (𝒜 σ)}
    {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r : aux_sym_9784 C R} (h : AuxNs1708 F 𝒰 s u t r) :
    AuxNs1708 F' 𝒰 s (fun k σ => (t k σ).aux_sym_159) (fun c σ => (u c σ).aux_sym_159) r.aux_sym_159 := by
  intro ι κ _ _ b a m
  rw [AuxNs1445.matrix_eq_lem_252]
  refine (h (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose).congr fun σ => ?_
  rw [matrix_lem_17 hm]
  simp only [MatrixNs2.aux_eq_lem_14048, aux_sym_340.aux_eq_lem_236, Function.comp, Tag.aux_sym_191, mul_neg, neg_neg]

end aux_sym_4249.AuxNs65
