import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolyMatrix91

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

namespace AuxNs3055

section h_step_13898
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def AuxNs449 {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem aux_iff_lem_2008 {R : Type} [CommRing R] {x y : WittVector p R} :
    AuxNs449 m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem AuxNs449.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : AuxNs449 m x y)
    (h' : AuxNs449 m y z) : AuxNs449 m x z := Eq.trans h h'

private theorem AuxNs449.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : AuxNs449 m x x')
    (h' : AuxNs449 m y y') : AuxNs449 m (x + y) (x' + y') := by
  unfold AuxNs449 at *
  rw [map_add, map_add, h, h']

private theorem AuxNs449.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : AuxNs449 m x x')
    (h' : AuxNs449 m y y') : AuxNs449 m (x * y) (x' * y') := by
  unfold AuxNs449 at *
  rw [map_mul, map_mul, h, h']

private theorem AuxNs449.aux_sym_39 {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, AuxNs449 m (f a) (g a)) : AuxNs449 m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold AuxNs449 at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem aux_lt_lem_1340 {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem coeff_lem_88 {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (aux_sym_3790 p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := aux_sym_384 fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [aux_sym_3790, WittVector.coeff_mk]

private theorem witt_lem_20 {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : aux_sym_3628 p ι T) (l : ι) :
    AuxNs449 m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (aux_sym_3790 p _ R l)) (η l) := by
  rw [aux_iff_lem_2008]
  intro j hj
  rw [WittVector.map_coeff, coeff_lem_88, aux_lt_lem_1340 hj]
  exact aeval_X _ _

private theorem aux_eq_lem_15953 {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : aux_sym_3628 p ι A} (h : ∀ l, AuxNs449 m (z l) (z' l)) (Q : AuxStruct4 R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact aux_iff_lem_2008.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem aux_lem_29786 {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : aux_sym_3628 p ι A) (Q : AuxStruct4 K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem coeff_mem_lem_57 {ι μ S : Type} [CommRing S]
    (η : aux_sym_3628 p ι (AuxStruct4 S fun _ : μ => m + 1)) (P : AuxStruct4 S fun _ : ι => m + 1)
    (I : aux_sym_87 fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end h_step_13898

section AuxNs5479
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (AuxStruct4 S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * aux_sym_3790 p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : aux_sym_87 fun _ : κ => m + 1) (I : aux_sym_87 fun _ : μ => m + 1) :
    AuxNs536 K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => aux_sym_3790 p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem aux_lem_12708 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : aux_sym_87 fun _ : κ => m + 1) (I : aux_sym_87 fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => aux_sym_3790 p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := aux_lem_29786 (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => aux_sym_3790 p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : AuxStruct4 S fun _ : μ => m + 1 => P.coeff I) (aux_eq_lem_15953 (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine AuxNs449.aux_sym_39 _ fun k => AuxNs449.mul ?_ ?_
  · rw [aux_iff_lem_2008]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [coeff_lem_88, aux_lt_lem_1340 hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [aux_iff_lem_2008]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [coeff_lem_88, coeff_lem_88, aux_lt_lem_1340 hj, aux_lt_lem_1340 hj]
    exact map_X (e : (AuxStruct4 K fun _ : κ × μ => m + 1) →+* S) _

private theorem aux_eq_lem_16646 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : aux_sym_3628 p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : AuxNs536 K (m + 1) ι) :
    aux_sym_6637 p m x (ν * a) Q = ev S _ (row p m a) (aux_sym_6637 p m x ν Q) := by
  rw [aux_sym_6637, aux_sym_6637, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), aux_lem_29786]
  symm
  apply aux_eq_lem_15953
  intro l
  simp only [map_add, map_sum, map_mul]
  refine AuxNs449.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (AuxNs449.add ?_ (AuxNs449.aux_sym_39 _ fun k => AuxNs449.mul ?_ ?_)) ?_
  · rw [aux_iff_lem_2008]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [aux_iff_lem_2008]; intro j _; simp [WittVector.map_coeff, ev]
  · exact witt_lem_20 (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          aux_sym_3790 p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem eq_of_witt_matrix_lem {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : aux_sym_3628 p κ S) (a : Matrix κ μ (WittVector p S)) (Q : AuxNs536 K (m + 1) κ) :
    aux_sym_6637 p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [aux_sym_6637, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), aux_lem_29786]
  symm
  apply aux_eq_lem_15953
  intro l
  simp only [Pi.add_apply, aux_sym_3628.map, map_add]
  refine AuxNs449.add ?_ ?_
  · rw [aux_iff_lem_2008]; intro j _; simp [WittVector.map_coeff, ev]
  · exact witt_lem_20 (row p m a) l

end AuxNs5479

section h_step_40662
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def aux_sym_2265 {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem aux_mono_lem_122 {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (aux_sym_2265 (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem mvpoly_mem_lem_31 {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ aux_sym_2265 w 0 := by
  rw [aux_sym_2265, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem aux_le_lem_6337 {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    aux_sym_2265 (K := K) w a * aux_sym_2265 w c ≤ aux_sym_2265 w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [aux_sym_2265, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy aux_sym_6589)

private theorem mvpoly_mem_lem_37 {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ aux_sym_2265 w n := by
  rw [aux_sym_2265, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def AuxNs427 {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (aux_sym_384 fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (AuxStruct4 S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem sum_mem_of_witt_finset_lem_5 {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (aux_sym_384 fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (aux_sym_1264 : ∀ a b, AuxNs427 (p := p) Φ ω γ a → AuxNs427 Φ ω γ b → AuxNs427 Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (AuxStruct4 S fun _ : μ => m + 1)} (h : ∀ k, AuxNs427 Φ ω γ (f k)) :
    AuxNs427 Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact aux_sym_1264 _ _ (h k) ih

omit [Fact p.Prime] in
private theorem finsupp_sum_lem_9 {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : aux_sym_87 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (aux_sym_8248 p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, aux_sym_8248, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem finsupp_lem_67 {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : aux_sym_384 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem finsupp_lem_47 {ι : Type} [Finite ι] (b : aux_sym_87 fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : aux_sym_384 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end h_step_40662

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem aux_sym_110 (hS : AuxNs312) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : aux_sym_87 fun _ : κ => m + 1) (I : aux_sym_87 fun _ : μ => m + 1) {b : aux_sym_87 fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, aux_sym_8248 p b (i, k) : ℕ) : ℤ) - aux_sym_8248 p I' i) +
        ∑ k, c k * (((∑ i, aux_sym_8248 p b (i, k) : ℕ) : ℤ) - aux_sym_8248 p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (AuxStruct4 K fun _ : κ × μ => m + 1) μ
    (aux_sym_2265 fun v : aux_sym_384 (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : aux_sym_384 (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (aux_mono_lem_122 _) (mvpoly_mem_lem_31 _) (aux_le_lem_6337 _)
  dsimp only at h
  obtain ⟨aux_sym_1264, hmul, aux_sym_398⟩ := h
  have hη : ∀ i, AuxNs427 (p := p) (m := m)
      (aux_sym_2265 (K := K) fun v : aux_sym_384 (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : aux_sym_384 (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => aux_sym_3790 p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine sum_mem_of_witt_finset_lem_5 (fun a b ha hb => (aux_sym_1264 _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, coeff_lem_88, aux_lt_lem_1340 hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply mvpoly_mem_lem_37
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [coeff_lem_88, aux_lt_lem_1340 hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert mvpoly_mem_lem_31 (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := aux_sym_398 κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := finsupp_sum_lem_9 (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := finsupp_sum_lem_9 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have aux_sym_7858 := finsupp_sum_lem_9 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have aux_sym_755 : (fun v : aux_sym_384 (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 aux_sym_7858
  rw [aux_sym_755] at hbw
  rw [e1, e2, aux_sym_7858, ← finsupp_lem_67 hΓ, ← finsupp_lem_67 hΓ, ← finsupp_lem_47] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (aux_sym_8248 p b (i, k) : ℤ))]
  linarith

end Main

end AuxNs3055

open AuxNs3055 in
theorem aux_lem_31607 : AuxNs3055 := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := aux_sym_110 hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun aux_sym_5270 => ?_, by omega⟩
    · have hp := aux_sym_110 hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := aux_sym_110 hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, aux_sym_8248 p b (i0, k) : ℕ) : ℤ) = aux_sym_8248 p I' i0 := by
        by_contra aux_sym_8036
        rcases lt_or_gt_of_ne aux_sym_8036 with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := aux_sym_110 hS hΓ 0 (fun k => if k = aux_sym_5270 then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := aux_sym_110 hS hΓ 0 (fun k => if k = aux_sym_5270 then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, aux_sym_8248 p b (i, aux_sym_5270) : ℕ) : ℤ) = aux_sym_8248 p I aux_sym_5270 := by
        by_contra aux_sym_8036
        rcases lt_or_gt_of_ne aux_sym_8036 with h | h <;> nlinarith
      exact_mod_cast this
  · rw [aux_eq_lem_16646, coeff_mem_lem_57]
    exact Finset.sum_congr rfl fun I' _ => by rw [aux_lem_12708]
  · rw [eq_of_witt_matrix_lem, coeff_mem_lem_57]
    exact Finset.sum_congr rfl fun I' _ => by rw [aux_lem_12708]

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391

theorem aux_lem_6513 : wittMatrixSubmoduleDef → AuxNs1246 → AuxNs2174 → wittSubmodulePrimeDef →
    wittMatrixSubmoduleDef_2 → auxDef_8837 := by
  intro hG h_step_7875 h_step_5337 h_step_33188 hSE aux_sym_9614 h_step_15425 h_step_8321 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ h_step_44554 hB hQ h_step_6948 h_step_26873 h_step_16022 hidx h_step_50472
  obtain ⟨G, h1, h2, h3, h4⟩ := hG h_step_15425 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ h_step_16022 hidx
  rw [h1 ν]
  refine hSE aux_sym_9614 p m c d K S ι κ η ν w 𝔅 k G h_step_26873 ?_ h4
  refine h_step_33188 h_step_5337 h_step_8321 p m B d K _ ι (mvpolySubmoduleCoeffDef_3 𝔅) G h_step_44554 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine h_step_7875 p m B T K _ ι κ Q (aux_sym_3628.map C x) (wittMatrixDef_2 p m S ι κ) a k I ha h_step_6948 h_step_50472 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (mvpolySubmoduleCoeffDef_3 𝔅).zero_mem)

end aux_sym_5167.AuxNs1036

end
