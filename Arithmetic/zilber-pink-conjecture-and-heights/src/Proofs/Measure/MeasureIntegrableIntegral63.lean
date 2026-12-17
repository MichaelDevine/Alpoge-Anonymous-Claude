module

public import Proofs.Measure.MeasureMatrixPrime
public import Proofs.Measure.MeasureIntegrableIntegral57
import Proofs.Measure.MeasurableMeasureIntegrable61

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1079
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false

section AuxNs1888
variable {N : Type} [AuxClass N] {Q : aux_sym_1917 N → Prop} {f : auxDef_6965 N} {x x' : aux_sym_1917 N}

theorem aux_sym_10654 (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem aux_eq_lem_12284 (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + f (aux_sym_10109.aux_sym_352 x' x (-ϑ)) := by
  have r := h.raise (aux_sym_10109.aux_sym_352 x' x (-ϑ)) ϑ (aux_sym_10654 hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := aux_sym_10654 hx' hx (-ϑ)
  have v' := aux_sym_10654 hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_sym_2890]
    | intro i j; cases i <;> cases j <;> simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_sym_2890]
variable (f x x') in
def aux_sym_10411 (ϑ : ℝ) : ℝ := (f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (f (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)

private theorem aux_lem_24640 (φ : aux_sym_1917 N → aux_sym_1917 N) (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).auxDef_11642 φ = aux_sym_10109.aux_sym_352 (φ x) (φ x') ϑ := by
  unfold aux_sym_10109.auxDef_11642 aux_sym_10109.aux_sym_352
  congr 1
  funext b
  cases b <;> rfl

theorem aux_eq_lem_16388 : aux_sym_10411 f x x' = aux_sym_10411 f x' x :=
  funext fun _ => add_comm _ _
theorem aux_eq_lem_3346 (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (auxDef_77 N)}
    (hg : AuxNs4763 g) : aux_sym_10411 f (x.move g) (x'.move g) = aux_sym_10411 f x x' := by
  funext ϑ
  simp only [aux_sym_10411, ← h.move _ g (aux_sym_10654 hx hx' ϑ) hg, ← h.move _ g (aux_sym_10654 hx' hx ϑ) hg,
    aux_lem_24640]
theorem aux_eq_lem_9647 (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.AuxNs6217 I)
    (hI' : x'.AuxNs6217 I) {w : aux_sym_1917 N} (hw : Q w) (hw' : w.AuxNs6217 I') (hd : Disjoint I I') :
    aux_sym_10411 f (x.add w) (x'.add w) = aux_sym_10411 f x x' := by
  funext ϑ
  simp only [aux_sym_10411, ← h.context _ I I' w (aux_sym_10654 hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (aux_sym_10654 hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    aux_lem_24640]
variable [DecidableEq N]

theorem aux_sym_9886 (R : AuxNs5217 Q f) (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    AuxNs423.aux_sym_3447 n n' ϑ = f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ := by
  have p : R.T.aux_sym_9569 (-ϑ) (R.U x') = (AuxNs3889.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.fld_178, neg_neg]
    try rfl
  rw [← R.aux_eq_lem_293 hx hx' h, ← hn, p, AuxStruct262.ennreal_eq_lem_27,
    ENNReal.toReal_ofReal (AuxStruct315.aux_le_lem_9282 _ _)]
  rfl
theorem aux_eq_lem_14954 (R : AuxNs5217 Q f) (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    aux_sym_10411 f x x' = fun ϑ => AuxNs423.aux_sym_3447 n n' ϑ + AuxNs423.aux_sym_3447 n' n ϑ := by
  funext ϑ
  simp only [aux_sym_10411, aux_sym_9886 R h hx hx' hn hn', aux_sym_9886 R h hx' hx hn' hn]
end AuxNs1888

section AuxNs4147
variable {L : Type*} [Lattice L] [AuxNs3889 L] (F G : AuxNs423 L)
theorem aux_le_lem_9860 (r : ℝ) : 0 ≤ AuxNs423.aux_sym_3447 F G r := AuxStruct315.aux_le_lem_9282 _ _
theorem aux_lem_19822 : Antitone (AuxNs423.aux_sym_3447 F G) :=
  fun _ _ hr => AuxStruct315.aux_le_lem_9646 _ (G.aux_mono_lem_124 hr)
theorem integral_dist_eq_lem_6 :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (AuxNs423.aux_sym_3447 F G r + AuxNs423.aux_sym_3447 G F r) := by
  rw [AuxNs423.integral_dist_eq_lem_3, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (aux_le_lem_9860 F G r) (aux_le_lem_9860 G F r)))]
end AuxNs4147

section Cube
variable {q : ℕ} {I : Finset aux_sym_247} {x : Bool → aux_sym_1917 aux_sym_247}

variable (x) in
def aux_sym_8728 (A : Finset (Fin q)) (s : Fin q → Bool) : aux_sym_1917 aux_sym_247 :=
  aux_sym_1917.aux_sym_39 A fun i => (x (s i)).aux_decl_2 i

variable (I) in
def aux_sym_97 (A : Finset (Fin q)) : Finset aux_sym_247 := A.biUnion fun i => I.image (aux_sym_247.aux_sym_240 i)

private theorem aux_lem_6876 {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (aux_sym_247.aux_sym_240 i)) (I.image (aux_sym_247.aux_sym_240 j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (aux_sym_247.aux_lem_20930 e).1.symm)
theorem of_finset_lem_278 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (aux_sym_247.aux_sym_240 i)) (aux_sym_97 I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => aux_lem_6876 (j := j) fun e => h (e ▸ hj)
theorem eq_of_finset_lem_401 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    aux_sym_8728 x (insert i A) s = ((x (s i)).aux_decl_2 i).add (aux_sym_8728 x A s) :=
  aux_sym_1917.eq_of_finset_lem_8 A i _
theorem eq_of_finset_lem_147 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    aux_sym_8728 x A (Function.update s i b) = aux_sym_8728 x A s := by
  unfold aux_sym_8728 aux_sym_1917.aux_sym_39
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).aux_decl_2 j t = (x (s j)).aux_decl_2 j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).AuxNs6217 I)
include hx

theorem of_finset_lem_23 (A : Finset (Fin q)) (s : Fin q → Bool) : (aux_sym_8728 x A s).AuxNs6217 (aux_sym_97 I A) :=
  aux_sym_1917.i_union_of_finset_lem_4 A _ _ (fun i _ => (hx _).aux_decl_2 i) fun _ _ _ _ => aux_lem_6876
variable {f : auxDef_6965 aux_sym_247} (h : AuxNs263 aux_sym_1917.AuxNs392 f)
include h

theorem aux_eq_lem_7138 (c : ℕ) (b : Bool) :
    aux_sym_10411 f ((x b).aux_decl_2 c) ((x !b).aux_decl_2 c) = aux_sym_10411 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c I
  rw [hg _ (hx b), hg _ (hx !b), aux_eq_lem_3346 h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [aux_eq_lem_16388, rfl]
theorem finset_lem_52 (s : Fin q → Bool) (i : Fin q) :
    aux_sym_10411 f (aux_sym_8728 x Finset.univ s) (aux_sym_8728 x Finset.univ (Function.update s i !s i)) =
      aux_sym_10411 f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), eq_of_finset_lem_401, eq_of_finset_lem_401, Function.update_self,
    eq_of_finset_lem_147 hi, aux_eq_lem_9647 h ⟨_, (hx _).aux_decl_2 i⟩ ⟨_, (hx _).aux_decl_2 i⟩ ((hx _).aux_decl_2 i)
      ((hx _).aux_decl_2 i) ⟨_, of_finset_lem_23 hx _ s⟩ (of_finset_lem_23 hx _ s) (of_finset_lem_278 hi)]
  exact aux_eq_lem_7138 hx h i (s i)
end Cube

section Zero
variable (Z : aux_sym_142) {x x' : aux_sym_1917 aux_sym_247}

theorem dist_eq_lem_121 (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) :
    Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : aux_sym_6440.aux_decl_825 (Z.F x) (Z.F x') = measureProdDef p q r :=
    aux_sym_6440.eq_of_measure_lem_8 fun a b => by rw [aux_sym_6440.aux_eq_lem_1601, aux_eq_lem_11806, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [aux_sym_6440.aux_sym_4449, law, integral_eq_lem_6]
  rw [Z.rep.aux_lem_28390 aux_sym_10855 Z.model hx hx' ϑ, law, integral_eq_lem_37 hd]
theorem dist_eq_lem_120 (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    aux_sym_10411 Z.J x x' = fun ϑ => 2 * integralDef_4 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [aux_sym_10411, dist_eq_lem_121 Z hx hx', dist_eq_lem_121 Z hx' hx, dist_comm]
  ring
theorem dist_of_finset_lem {I I' : Finset aux_sym_247} {y y' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I)
    (hy : y.AuxNs6217 I') (hy' : y'.AuxNs6217 I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact aux_sym_3844.Indep.dist_eq_lem_39 (Z.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.aux_sym_5814 aux_sym_10855 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.aux_sym_5814 aux_sym_10855 Z.model ⟨I, hx'⟩).1.symm)
theorem integrable_integral_eq_lem_2 (hx : x.AuxNs392) (hx' : x'.AuxNs392) : IntegrableOn (aux_sym_10411 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, aux_sym_10411 Z.J x x' ϑ :=
  Z.rep.dist_lem aux_sym_10855 Z.model hx hx'
theorem dist_card_of_finset_lem {q : ℕ} {I : Finset aux_sym_247} {x : Bool → aux_sym_1917 aux_sym_247} (hx : ∀ b, (x b).AuxNs6217 I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (aux_sym_8728 x A s)) (Z.F (aux_sym_8728 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [aux_sym_8728, aux_sym_1917.aux_eq_lem_8]
  | insert i A hi ih =>
    simp only [eq_of_finset_lem_401]
    rw [dist_of_finset_lem Z ((hx (s i)).aux_decl_2 i) ((hx !s i).aux_decl_2 i) (of_finset_lem_23 hx A s)
      (of_finset_lem_23 hx A _) (of_finset_lem_278 hi), ih,
      (integrable_integral_eq_lem_2 Z ⟨_, (hx (s i)).aux_decl_2 i⟩ ⟨_, (hx !s i).aux_decl_2 i⟩).2,
      aux_eq_lem_7138 hx Z.model.aux_sym_8186 i (s i), ← (integrable_integral_eq_lem_2 Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : aux_sym_142) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : aux_sym_1917 aux_sym_247}
include hℓ

theorem log_le_lem_814 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 aux_sym_247 ρ κ}
    (hs : s.AuxNs91 aux_sym_1917.AuxNs392) {C : ℝ} (hC : ∀ sh w, MatrixSumStruct2 s.v sh w → matrixLogSumDef s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.aux_sym_1155.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem aux_le_lem_10143 (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) :
    aux_sym_10411 Z.J x x' ϑ - 2 ≤ aux_sym_10411 (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : aux_sym_1917 aux_sym_247) (hy : y.AuxNs392) (hy' : y'.AuxNs392) =>
    log_le_lem_814 Z hℓ (aux_sym_10654 hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have aux_sym_6188 := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at aux_sym_6188
      simpa [matrixLogSumDef, aux_sym_10109.aux_sym_352, Fintype.sum_bool, Finset.univ_unique] using aux_sym_6188
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have h_step_48 : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [aux_sym_10411]
  nlinarith
variable (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ))
include R

theorem dist_lem_6 : ∃ n : {x : aux_sym_1917 aux_sym_247 // x.AuxNs392} → R.T.X, ∀ x x',
    IntegrableOn (aux_sym_10411 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (aux_sym_10411 (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ aux_sym_10411 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, aux_sym_10411 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt aux_sym_2202 using fun y : {x : aux_sym_1917 aux_sym_247 // x.AuxNs392} =>
    R.aux_lem_27891 aux_sym_10855 Z.model (Z.model.of_prime_lem_7 hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [aux_eq_lem_14954 R (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ) y.2 y'.2 (aux_sym_2202 y).1 (aux_sym_2202 y').1]
  exact ⟨(AuxNs423.integrable_lem_15 _ _).add (AuxNs423.integrable_lem_15 _ _),
    (aux_lem_19822 _ _).add (aux_lem_19822 _ _), fun _ => add_nonneg (aux_le_lem_9860 _ _ _)
      (aux_le_lem_9860 _ _ _), integral_dist_eq_lem_6 _ _⟩
theorem integral_le_of_finset_lem_3 {I : Finset aux_sym_247} {x : Bool → aux_sym_1917 aux_sym_247} (hx : ∀ b, (x b).AuxNs6217 I) :
    ∫ ϑ in Ioi 0, aux_sym_10411 Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, aux_sym_10411 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨aux_sym_8060, h_step_31441⟩ := dist_lem_6 Z hℓ R
  have plus : ∀ b, (x b).AuxNs392 := fun b => ⟨I, hx b⟩
  have cont : Continuous (aux_sym_10411 Z.J (x true) (x false)) := by
    rw [dist_eq_lem_120 Z (plus true) (plus false)]
    exact continuous_const.mul (continuous_lem_161 _)
  refine integral_le_of_integrable_lem_3 (integrable_integral_eq_lem_2 Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have aux_sym_10535 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (aux_sym_8728 x Finset.univ s).AuxNs392 :=
    fun s => ⟨_, of_finset_lem_23 hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, aux_sym_10411 Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (aux_sym_8060 ⟨_, pc s⟩) (aux_sym_8060 ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := h_step_31441 ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have aux_sym_7769 : dist (Z.F (aux_sym_8728 x Finset.univ s)) (Z.F (aux_sym_8728 x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg aux_sym_10535.le dist_nonneg)).1 (by
        rw [dist_card_of_finset_lem Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := integral_le_of_integrable_continuous_lem cont int nn aux_sym_10535 hξ fun t => by
      have g := aux_le_lem_10143 Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [dist_eq_lem_120 Z (pc _) (pc _), aux_sym_7769, aux_eq_lem_6884 aux_sym_10535.le] at g
      simp only [dist_eq_lem_120 Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((AuxNs355.dist_sum_le_lem_8 _ fun s => aux_sym_8060 ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(h_step_31441 ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, finset_lem_52 hx (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ)]))
  simp at key
  nlinarith
theorem aux_eq_lem_8326 (hx : x.AuxNs392) (hx' : x'.AuxNs392) {ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ) :
    Z.Δ ℓ (aux_sym_10109.aux_sym_352 x x' ϑ) = Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) := by
  obtain ⟨I, hI⟩ := aux_sym_1917.aux_lem_6477 (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨aux_sym_8060, h_step_31441⟩ := dist_lem_6 Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.aux_sym_1155.le ℓ hℓ _ (aux_sym_10654 hx hx' t))
    (Z.model.aux_sym_1155.le ℓ hℓ _ (aux_sym_10654 hx' hx t))
  have e := eq_of_integrable_integral_lem (h_step_31441 ⟨x, hx⟩ ⟨x', hx'⟩).1 (integrable_integral_eq_lem_2 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_le_of_finset_lem_3 Z hℓ R hI) (h_step_31441 ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [dist_eq_lem_120 Z hx hx']
      exact continuous_const.mul (continuous_lem_161 _)) aux_sym_4395
  have := le ϑ
  simp only [aux_sym_10411] at e
  linarith [this.1, this.2]
end Prime

end aux_sym_4249.AuxNs1079
