module

public import Proofs.Measure.MeasureMatrixPrime
public import Proofs.Measure.MeasureIntegrableIntegral3
import Proofs.Measure.MeasurableMeasureIntegrableLe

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
  have le : ∀ {x x' : aux_sym_1917 N}, Q x → Q x' → ∀ ϑ, f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + f (aux_sym_10109.aux_sym_352 x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have aux_sym_6589 := aux_sym_10654 hx' hx (-ϑ)
      have raise := h.raise _ ϑ aux_sym_6589
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨aux_sym_6589.1, aux_sym_6589.2⟩ (aux_sym_10654 hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_sym_2890]
      · rintro (_ | _) (_ | _) <;> simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_sym_2890]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def aux_sym_10411 (ϑ : ℝ) : ℝ := (f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ) + (f (aux_sym_10109.aux_sym_352 x' x ϑ) - ϑ)

theorem aux_eq_lem_16388 : aux_sym_10411 f x x' = aux_sym_10411 f x' x := funext fun _ => add_comm _ _

theorem aux_eq_lem_3346 (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) :
    aux_sym_10411 f (x.move g) (x'.move g) = aux_sym_10411 f x x' := by
  have e : ∀ {x x' : aux_sym_1917 N}, Q x → Q x' → ∀ ϑ, f (aux_sym_10109.aux_sym_352 (x.move g) (x'.move g) ϑ) = f (aux_sym_10109.aux_sym_352 x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (aux_sym_10654 hx hx' ϑ) hg]
      simp only [aux_sym_10109.aux_sym_352, aux_sym_10109.auxDef_11642, apply_ite (aux_sym_1917.move g)]
  funext ϑ
  rw [aux_sym_10411, e hx hx', e hx' hx, aux_sym_10411]

theorem aux_eq_lem_9647 (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.AuxNs6217 I) (hI' : x'.AuxNs6217 I)
    {w : aux_sym_1917 N} (hw : Q w) (hw' : w.AuxNs6217 I') (hd : Disjoint I I') : aux_sym_10411 f (x.add w) (x'.add w) = aux_sym_10411 f x x' := by
  have e : ∀ {x x' : aux_sym_1917 N}, Q x → Q x' → x.AuxNs6217 I → x'.AuxNs6217 I → ∀ ϑ,
      f (aux_sym_10109.aux_sym_352 (x.add w) (x'.add w) ϑ) = f (aux_sym_10109.aux_sym_352 x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (aux_sym_10654 hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [aux_sym_10109.aux_sym_352, aux_sym_10109.auxDef_11642, apply_ite fun y : aux_sym_1917 N => y.add w]
  funext ϑ
  rw [aux_sym_10411, e hx hx' hI hI', e hx' hx hI' hI, aux_sym_10411]

variable [DecidableEq N]

theorem aux_sym_9886 (R : AuxNs5217 Q f) (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : AuxNs423.aux_sym_3447 n n' ϑ = f (aux_sym_10109.aux_sym_352 x x' ϑ) - ϑ := by
  have shift : (AuxNs3889.shift ϑ n'.pt).1 = R.T.aux_sym_9569 (-ϑ) n'.pt.1 := by
    rw [R.T.fld_178, neg_neg]
    rfl
  have idx := aux_sym_223.aux_eq_lem_10697 n.pt.2 (n.pt ⊓ AuxNs3889.shift ϑ n'.pt).2
  rw [aux_sym_223.aux_sym_204, Sublattice.coe_inf, R.T.fld_2898, R.T.aux_sym_7315 inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.aux_eq_lem_293 hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem aux_eq_lem_14954 (R : AuxNs5217 Q f) (h : AuxNs263 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : aux_sym_10411 f x x' = fun ϑ => AuxNs423.aux_sym_3447 n n' ϑ + AuxNs423.aux_sym_3447 n' n ϑ :=
  funext fun ϑ => by rw [aux_sym_9886 R h hx hx' hn hn', aux_sym_9886 R h hx' hx hn' hn, aux_sym_10411]
end AuxNs1888

section AuxNs4147
variable {L : Type*} [Lattice L] [AuxNs3889 L] (F G : AuxNs423 L)
theorem aux_le_lem_9860 (r : ℝ) : 0 ≤ AuxNs423.aux_sym_3447 F G r := AuxStruct315.aux_le_lem_9282 _ _
theorem aux_lem_19822 : Antitone (AuxNs423.aux_sym_3447 F G) := fun _ _ h => AuxStruct315.aux_le_lem_9646 _ (G.aux_mono_lem_124 h)
theorem integral_dist_eq_lem_6 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (AuxNs423.aux_sym_3447 F G r + AuxNs423.aux_sym_3447 G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (aux_le_lem_9860 F G r) (aux_le_lem_9860 G F r)))
end AuxNs4147

section Cube
variable {q : ℕ} {I : Finset aux_sym_247} {x : Bool → aux_sym_1917 aux_sym_247}

variable (x) in
def aux_sym_8728 (A : Finset (Fin q)) (s : Fin q → Bool) : aux_sym_1917 aux_sym_247 := aux_sym_1917.aux_sym_39 A fun i => (x (s i)).aux_decl_2 i

variable (I) in
def aux_sym_97 (A : Finset (Fin q)) : Finset aux_sym_247 := A.biUnion fun i => I.image (aux_sym_247.aux_sym_240 i)

private theorem aux_lem_6876 {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (aux_sym_247.aux_sym_240 i)) (I.image (aux_sym_247.aux_sym_240 j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (aux_sym_247.aux_lem_20930 e).1).symm

theorem of_finset_lem_278 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (aux_sym_247.aux_sym_240 i)) (aux_sym_97 I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => aux_lem_6876 fun e => h (e ▸ hj)

theorem eq_of_finset_lem_401 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    aux_sym_8728 x (insert i A) s = ((x (s i)).aux_decl_2 i).add (aux_sym_8728 x A s) := aux_sym_1917.eq_of_finset_lem_8 A i _

theorem eq_of_finset_lem_147 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    aux_sym_8728 x A (Function.update s i b) = aux_sym_8728 x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).aux_decl_2 j t = (x (s j)).aux_decl_2 j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [aux_sym_8728, aux_sym_1917.aux_sym_39, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).AuxNs6217 I)
include hx

theorem of_finset_lem_23 (A : Finset (Fin q)) (s : Fin q → Bool) : (aux_sym_8728 x A s).AuxNs6217 (aux_sym_97 I A) :=
  aux_sym_1917.i_union_of_finset_lem_4 A _ _ (fun _ _ => (hx _).aux_decl_2 _) fun _ _ _ _ => aux_lem_6876

variable {f : auxDef_6965 aux_sym_247} (h : AuxNs263 aux_sym_1917.AuxNs392 f)
include h

theorem aux_eq_lem_7138 (c : ℕ) (b : Bool) : aux_sym_10411 f ((x b).aux_decl_2 c) ((x !b).aux_decl_2 c) = aux_sym_10411 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c I
  rw [hg _ (hx _), hg _ (hx _), aux_eq_lem_3346 h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [aux_eq_lem_16388, rfl]

theorem finset_lem_52 (s : Fin q → Bool) (i : Fin q) :
    aux_sym_10411 f (aux_sym_8728 x Finset.univ s) (aux_sym_8728 x Finset.univ (Function.update s i !s i)) = aux_sym_10411 f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), eq_of_finset_lem_401, eq_of_finset_lem_401, eq_of_finset_lem_147 out, Function.update_self,
    aux_eq_lem_9647 h ⟨_, (hx _).aux_decl_2 _⟩ ⟨_, (hx _).aux_decl_2 _⟩ ((hx _).aux_decl_2 _) ((hx _).aux_decl_2 _) ⟨_, of_finset_lem_23 hx _ s⟩
      (of_finset_lem_23 hx _ s) (of_finset_lem_278 out), aux_eq_lem_7138 hx h]
end Cube

section Zero
variable (Z : aux_sym_142) {x x' : aux_sym_1917 aux_sym_247}

theorem dist_eq_lem_121 (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) :
    Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : aux_sym_6440.aux_decl_825 (Z.F x) (Z.F x') = measureProdDef p q r :=
    aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => (aux_eq_lem_11806 p q r a b).trans (h a b).symm
  rw [Z.rep.aux_lem_28390 aux_sym_10855 Z.model hx hx', law, integral_eq_lem_37]
  rw [aux_sym_6440.aux_sym_4449, law, integral_eq_lem_6]

theorem dist_eq_lem_120 (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    aux_sym_10411 Z.J x x' = fun ϑ => 2 * integralDef_4 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [aux_sym_10411, dist_eq_lem_121 Z hx hx', dist_eq_lem_121 Z hx' hx, dist_comm (Z.F x')]
  ring

theorem dist_of_finset_lem {I I' : Finset aux_sym_247} {y y' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) (hy : y.AuxNs6217 I')
    (hy' : y'.AuxNs6217 I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset aux_sym_247} {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 A → ∀ a,
      AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact aux_sym_3844.Indep.dist_eq_lem_39 (Z.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.aux_sym_5814 aux_sym_10855 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.aux_sym_5814 aux_sym_10855 Z.model ⟨I, hx'⟩).1.symm)

theorem integrable_integral_eq_lem_2 (hx : x.AuxNs392) (hx' : x'.AuxNs392) : IntegrableOn (aux_sym_10411 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, aux_sym_10411 Z.J x x' ϑ := Z.rep.dist_lem aux_sym_10855 Z.model hx hx'

theorem dist_card_of_finset_lem {q : ℕ} {I : Finset aux_sym_247} {x : Bool → aux_sym_1917 aux_sym_247} (hx : ∀ b, (x b).AuxNs6217 I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (aux_sym_8728 x A s)) (Z.F (aux_sym_8728 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [aux_sym_8728, aux_sym_1917.aux_eq_lem_8]
  | insert i A hi ih =>
    rw [eq_of_finset_lem_401, eq_of_finset_lem_401, dist_of_finset_lem Z ((hx _).aux_decl_2 _) ((hx _).aux_decl_2 _) (of_finset_lem_23 hx _ _) (of_finset_lem_23 hx _ _)
      (of_finset_lem_278 hi), ih, (integrable_integral_eq_lem_2 Z ⟨_, (hx _).aux_decl_2 _⟩ ⟨_, (hx _).aux_decl_2 _⟩).2,
      aux_eq_lem_7138 hx Z.model.aux_sym_8186, ← (integrable_integral_eq_lem_2 Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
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
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.aux_sym_1155.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem aux_le_lem_10143 (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) : aux_sym_10411 Z.J x x' ϑ - 2 ≤ aux_sym_10411 (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : aux_sym_1917 aux_sym_247}, x.AuxNs392 → x'.AuxNs392 → Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) - Z.Δ ℓ (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_le_lem_814 Z hℓ (aux_sym_10654 hx hx' ϑ) fun _ _ => log_le_of_matrix_lem_5).trans (Real.log_le_log two_pos two)
  rw [aux_sym_10411, aux_sym_10411]
  linarith [one hx hx', one hx' hx]

variable (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ))
include R

theorem dist_lem_6 : ∃ n : {x : aux_sym_1917 aux_sym_247 // x.AuxNs392} → R.T.X, ∀ x x', IntegrableOn (aux_sym_10411 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (aux_sym_10411 (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ aux_sym_10411 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, aux_sym_10411 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.of_prime_lem_7 hℓ
  choose n hn _ using fun x : {x : aux_sym_1917 aux_sym_247 // x.AuxNs392} => R.aux_lem_27891 aux_sym_10855 Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [aux_eq_lem_14954 R hf.aux_sym_8186 x.2 x'.2 (hn x) (hn x')]
  exact ⟨(AuxNs423.integrable_lem_15 _ _).add (AuxNs423.integrable_lem_15 _ _), (aux_lem_19822 _ _).add (aux_lem_19822 _ _),
    fun _ => add_nonneg (aux_le_lem_9860 _ _ _) (aux_le_lem_9860 _ _ _), integral_dist_eq_lem_6 _ _⟩

theorem integral_le_of_finset_lem_3 {I : Finset aux_sym_247} {x : Bool → aux_sym_1917 aux_sym_247} (hx : ∀ b, (x b).AuxNs6217 I) :
    ∫ ϑ in Ioi 0, aux_sym_10411 Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, aux_sym_10411 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := dist_lem_6 Z hℓ R
  have plus : ∀ b, (x b).AuxNs392 := fun b => ⟨I, hx b⟩
  refine integral_le_of_integrable_lem_3 (integrable_integral_eq_lem_2 Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : aux_sym_1917 aux_sym_247 // x.AuxNs392} :=
    fun s => ⟨aux_sym_8728 x Finset.univ s, _, of_finset_lem_23 hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, aux_sym_10411 Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_card_of_finset_lem Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (integral_le_of_integrable_continuous_lem ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact dist_eq_lem_120 Z (plus _) (plus _) ▸ (continuous_lem_161 _).const_mul 2
    · refine le_of_eq_of_le ?_ (aux_le_lem_10143 Z hℓ (y s).2 (y _).2 _)
      simp only [dist_eq_lem_120 Z (plus _) (plus _), dist_eq_lem_120 Z (y _).2 (y _).2, dist, aux_eq_lem_6884 pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, aux_sym_10411 (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, finset_lem_52 hx (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ)]
  have aux_sym_8728 := (Finset.sum_le_sum fun s _ => diag s).trans (dist_sum_le_lem_8 (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at aux_sym_8728
  linarith [le_of_mul_le_mul_left aux_sym_8728 (Nat.cast_pos.2 Fintype.card_pos)]

theorem aux_eq_lem_8326 (hx : x.AuxNs392) (hx' : x'.AuxNs392) {ϑ : ℝ} (aux_sym_4395 : 0 ≤ ϑ) :
    Z.Δ ℓ (aux_sym_10109.aux_sym_352 x x' ϑ) = Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) := by
  have le : ∀ {x x' : aux_sym_1917 aux_sym_247}, x.AuxNs392 → x'.AuxNs392 → ∀ ϑ, Z.Δ ℓ (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ Z.J (aux_sym_10109.aux_sym_352 x x' ϑ) :=
    fun hx hx' ϑ => Z.model.aux_sym_1155.le ℓ hℓ _ (aux_sym_10654 hx hx' ϑ)
  obtain ⟨I, hI⟩ := aux_sym_1917.aux_lem_6477 (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := dist_lem_6 Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := eq_of_integrable_integral_lem int (integrable_integral_eq_lem_2 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (integral_le_of_finset_lem_3 Z hℓ R hI) anti (dist_eq_lem_120 Z hx hx' ▸ (continuous_lem_161 _).const_mul 2) aux_sym_4395
  rw [aux_sym_10411, aux_sym_10411] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end aux_sym_4249.AuxNs1079
