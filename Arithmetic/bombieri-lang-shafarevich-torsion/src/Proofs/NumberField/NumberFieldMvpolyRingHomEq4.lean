import Proofs.NumberField.NumberFieldMvpolyPoly49
import Proofs.NumberField.NumberFieldMvpolyMatrix64
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs MvPolynomial AuxNs604
noncomputable section

theorem aux_eq_lem_13676 {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : aux_sym_3628 k 2}
theorem mvpoly_prime_le_lem (G : aux_sym_7951 k 2) : AuxNs781 G → ∃ (r : ℕ) (C : Fin r → aux_sym_3628 k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.aux_sym_339 (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := aux_sym_9066 (h.aux_sym_339 (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).prime_lem_28.associated_of_dvd P.prime_lem_28 s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem aeval_eq_zero_of_finset_card_lem {A : aux_sym_7951 k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (aux_sym_9762 k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.AuxNs4442 P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := card_le_of_finset_aeval_lem hA n S fun v aux_sym_6589 => (hS v aux_sym_6589).elim fun x s => (s.1.aux_iff_lem_1017 hA).2 s.2
  rw [← P.aux_sym_3761] at this
  exact_mod_cast this)
theorem aeval_ne_zero_of_mvpoly_finset_lem_2 {ι : Type} (t : Finset ι) (C : ι → aux_sym_3628 k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : aux_sym_7951 k 2} (hG : AuxNs781 G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).prime_lem_28.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).aux_iff_lem_739 hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).aux_lem_14657.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).aux_lem_14657.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).aux_sym_1729
  rw [smul_eq_mul] at h2
  omega
theorem aux_sym_162 {g : AuxNs.aux_sym_328 k 2} (o : Over g P' P) (n' : ¬ aux_sym_1491 P') (n : ¬ aux_sym_1491 P) {U : Finset (aux_sym_9762 k P.Φ)} (hU : U.card = 3)
    {G : aux_sym_7951 k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, aux_sym_81 o.φ v ∈ U → v.AuxNs6466 P'.y G 1) : aux_sym_332 o.φ ≤ r * P'.e := by
  classical
  have h1 := aux_sym_1956 o.φ (U.biUnion (aux_sym_124 o.φ))
  have h2 := card_le_of_finset_aeval_lem hG h0 (U.biUnion (aux_sym_124 o.φ)) fun v aux_sym_6589 => h v (by simpa using aux_sym_6589)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((aux_iff_lem_755.1 s).symm.trans (aux_iff_lem_755.1 t)), aux_eq_lem_14586 n, aux_eq_lem_14586 n'] at h1
  simp only [sum_lem_28, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.aux_sym_3761, ← Nat.cast_mul] at h2
  omega
theorem aux_lem_8627 {g : AuxNs.aux_sym_328 k 2} (o : Over g P' P) (n : aux_sym_1491 P) : aux_sym_1491 P' := fun O a r e => by
  obtain ⟨z, hz⟩ := aux_exists_lem_536 P (aux_sym_81 o.φ O)
  have := (aux_sym_302 o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : AuxNs.aux_sym_328 k 2) (b : ℕ)
def aux_sym_2678 (x : Fin 3 → k) : Prop := ∃ G : aux_sym_7951 k 2, AuxNs781 G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.aux_sym_387^[m] y = c • g.aux_sym_387^[n] x) → eval y G = 0
def aux_sym_10123 (P : aux_sym_3628 k 2) : Set (aux_sym_9762 k P.Φ) := {v | ∃ x, v.AuxNs4442 P.y x ∧ aux_sym_2678 g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem aux_iff_lem_107 {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : aux_sym_2678 g b (a • g.aux_sym_387^[r] x) ↔ aux_sym_2678 g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, aux_eq_lem_13676 g.aux_eq_lem_140, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, aux_eq_lem_13676 g.aux_eq_lem_140, aux_eq_lem_13676 g.aux_eq_lem_140, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem aux_iff_lem_1085 {g' : AuxNs.aux_sym_328 k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.aux_sym_387 x = g.aux_sym_387^[r] x) (o : Over g' P' P)
    (v : aux_sym_9762 k P'.Φ) : v ∈ aux_sym_10123 g b P' ↔ aux_sym_81 o.φ v ∈ aux_sym_10123 g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.aux_decl_415 s, by rw [h, ← one_smul k (_^[r] x)]; exact (aux_iff_lem_107 one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.aux_lem_30106 P'.aux_ne_zero_lem_382
  obtain ⟨c, rfl⟩ := (o.aux_decl_415 hx).aux_lem_392 s
  exact ⟨x, hx, (aux_iff_lem_107 (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : AuxNs1847 K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem aux_lem_5590 {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.AuxStruct28 p) : f.AuxStruct28 (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := aux_eq_lem_13676 (F := f.aux_sym_47) fun (c : K) x => _root_.funext fun i => aeval_eq_lem_68 (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem mem_of_finset_lem_16 (S : Finset (aux_sym_360 K)) (h : ∀ p ∈ S, f.AuxStruct28 p.rep) : ∃ Z : Set (aux_sym_360 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (aux_decl_298 f) Z Z ∧ ∀ p ∈ Z, f.AuxStruct28 p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (aux_decl_298 f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := aux_decl_214 f p m
    obtain ⟨a', -, e2⟩ := aux_decl_214 f p n
    have aux_sym_7858 : (aux_decl_298 f)^[n] p = (aux_decl_298 f)^[m] p := by
      rw [← ((aux_decl_298 f)^[n] p).mk_rep, ← ((aux_decl_298 f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (aux_decl_298 f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, aux_sym_7858, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (aux_decl_298 f) (⋃ p ∈ S, Set.range fun n => (aux_decl_298 f)^[n] p) (⋃ p ∈ S, Set.range fun n => (aux_decl_298 f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := aux_decl_214 f p m
  obtain ⟨a', a0, e2⟩ := aux_decl_214 f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure AuxStruct302 (D : ℕ) where
  r : ℕ
  C : Fin r → aux_sym_3628 (aux_sym_7932 K) 2
  X : ∀ i, Finset (aux_sym_9762 (aux_sym_7932 K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, aux_sym_34 (C i) v ∧ ∃ p, f.AuxStruct28 p ∧ v.AuxNs4442 (C i).y (up p)
  aux_sym_3724 : ∀ i, δ * D * D < (X i).card → aux_sym_7622 (C i)
  aux_sym_8270 : Fin r → Fin r
  aux_sym_7136 : ∀ i, δ * D * D < (X i).card → ∃ o : Over (aux_sym_2528 f δ0) (C i) (C (aux_sym_8270 i)), ∀ v ∈ X i, aux_sym_81 o.φ v ∈ X (aux_sym_8270 i)

theorem aux_lt_lem_405 {D M : ℕ} (S : Finset (aux_sym_360 K)) (hG : ¬ AuxStruct27 D {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x})
    (hS : ∀ p ∈ S, f.AuxStruct28 p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : AuxStruct302 f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634, h_step_14060⟩ := mem_of_finset_lem_16 f S hS
  obtain ⟨G, m, aux_sym_6713, g1, g2, aux_sym_8244⟩ := not_not.1 hG
  obtain ⟨aux_sym_10718, aux_sym_1654⟩ := AuxNs781.mvpoly_eq_lem_164 (g1.map (algebraMap K (aux_sym_7932 K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (aux_sym_7932 K)).injective)).2 aux_sym_6713)
  have aux_sym_4651 : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (aux_sym_7932 K)) G) = 0 := fun p hp => (eval_eq_of_mvpoly_lem_26 _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (aux_sym_8244 _ ⟨p.rep_nonzero, h_step_14060 p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, aux_sym_10146⟩ := mvpoly_prime_le_lem _ aux_sym_10718
  generalize map (algebraMap K (aux_sym_7932 K)) G = G at aux_sym_10718 aux_sym_1654 aux_sym_4651 c1 c2
  have aux_sym_10046 : ∀ {L : Type} [Field L] [Algebra (aux_sym_7932 K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := aux_lem_9106 y G aux_sym_10718.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have aux_sym_1682 : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have aux_sym_4307 : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).aux_sym_1729
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (aux_sym_9762 (aux_sym_7932 K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, aux_sym_6738 (C i) v p :=
    ⟨fun i => ((aux_sym_7014.biUnion fun p _ => aux_lem_3333 (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, aux_sym_6738 (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have aux_sym_3724 : ∀ i, δ * D * D < (X i).card → aux_sym_7622 (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : aux_sym_7932 K →+* aux_sym_7932 K)) (C i).y (by
      rw [← eval₂_map]
      refine aeval_eq_zero_of_finset_card_lem ((C i).aux_lem_14657.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((aux_sym_1682 i).trans (Nat.le_mul_of_pos_left D δ0)) (aux_sym_1682 i)) h) fun v aux_sym_6589 => ?_
      obtain ⟨p, -, -, aux_sym_6589⟩ := (hX i v).1 aux_sym_6589
      have h1 := (aux_sym_6589.aux_iff_lem_1017 (C i).aux_lem_14657.2).1 ((aux_sym_9762.aux_iff_lem_1017 (C i).aux_lem_14657.2).2 (by
        rw [((C i).aux_iff_lem_739 (C i).aux_lem_14657.2).2 dvd_rfl]; exact v.aux_sym_9741 _))
      have h2 := MvPolynomial.map_eval (σ : aux_sym_7932 K →+* aux_sym_7932 K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : aux_sym_7932 K →+* aux_sym_7932 K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, aux_sym_6589, h2.symm⟩) fun c x => aux_lem_24133 (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have aux_sym_8270 : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (aux_sym_2528 f δ0) (C i) (C j), ∀ v ∈ X i, aux_sym_81 o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, aux_sym_5555⟩ := aux_sym_10046 _ (((aux_sym_2528 f δ0).aeval_eq_lem_87 _ G).symm.trans (aeval_eq_zero_of_finset_card_lem ((aux_sym_2528 f δ0).aux_lem_10327 aux_sym_10718.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (aux_sym_1654.le.trans g2)) (aux_sym_1682 i)) h) fun v aux_sym_6589 => by
        obtain ⟨p, a, -, aux_sym_6589⟩ := (hX i v).1 aux_sym_6589
        obtain ⟨c, c0, e⟩ := aux_ne_zero_lem_949 f δ0 p
        have aux_sym_5555 := aux_sym_4651 _ (aux_sym_2634 a)
        rw [e, aeval_eq_lem_68 aux_sym_10718.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at aux_sym_5555
        exact ⟨_, aux_sym_6589, ((aux_sym_2528 f δ0).aeval_eq_lem_87 _ G).trans aux_sym_5555⟩))
    obtain ⟨o⟩ := aux_lem_6010 _ (((C i).aux_iff_lem_739 ((aux_sym_2528 f δ0).aux_lem_10327 (C j).aux_lem_14657.2)).1
      (((aux_sym_2528 f δ0).aeval_eq_lem_87 _ _).trans aux_sym_5555))
    refine ⟨j, fun _ => ⟨o, fun v aux_sym_6589 => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 aux_sym_6589
    obtain ⟨c, c0, e⟩ := aux_ne_zero_lem_949 f δ0 p
    exact (hX j _).2 ⟨_, aux_sym_2634 a, b.aux_sym_81 (fun _ => ⟨_, rfl⟩) o (aux_sym_3724 i h), e ▸ aux_lem_22174 (o.aux_decl_415 s) c0⟩
  choose aux_sym_8270 aux_sym_7136 using aux_sym_8270
  refine ⟨⟨r, C, X, aux_sym_1682, aux_sym_10146, fun i v aux_sym_6589 => let ⟨p, a, b⟩ := (hX i v).1 aux_sym_6589; ⟨b.1, _, h_step_14060 p a, b.2⟩, aux_sym_3724, aux_sym_8270, aux_sym_7136⟩, ?_⟩
  choose c v aux_sym_6589 using fun p : S => (aux_sym_10046 _ (aux_sym_4651 _ (aux_sym_619 _ p.2))).imp fun i e => (C i).aux_lem_24376
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, aux_sym_5555⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ aux_sym_4307) hc)
  have aux_sym_3657 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, aux_sym_6738 (C i) w p.1
  have aux_sym_9236 := card_le_of_finset_lem_29 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, aux_sym_6738 (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (aux_lem_5275 _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, aux_lem_11789 (aux_sym_6589 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, aux_sym_6589 p⟩, aux_sym_6589 p⟩
  have aux_sym_4183 := Nat.pow_le_pow_left (aux_sym_1682 i) 2
  have aux_sym_7150 := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => aux_sym_6738 (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, aux_sym_6738 (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, aux_sym_619 _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem exists_of_finset_card_lem_2 {P : aux_sym_3628 (aux_sym_7932 K) 2} (d : aux_sym_7622 P) {S : Finset (aux_sym_9762 (aux_sym_7932 K) P.Φ)} (hS : ∀ v ∈ S, aux_sym_34 P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, AuxNs165 P O x ∧ AuxStruct27 n (aux_sym_9431 x (S : Set (aux_sym_9762 (aux_sym_7932 K) P.Φ))) := by
  classical
  have aux_sym_5555 : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt aux_sym_5555)
  obtain ⟨x₀, l1, aux_sym_1247⟩ := aux_sym_308 P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, aux_sym_2187, aux_sym_3490⟩ := aux_lem_2543 (hS O hO) l1 aux_sym_1247 _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) aux_sym_5555) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, aux_sym_10256, aux_sym_6523⟩ := aux_sym_2187.1.aux_decl_413 aux_sym_3490 _ (Finset.notMem_erase _ _) aux_sym_5555
  have aux_sym_2344 : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ aux_sym_9431 x (S : Set (aux_sym_9762 (aux_sym_7932 K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := aux_sym_6523 c hc
    obtain ⟨a, rfl⟩ := aux_sym_2187.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert aux_lem_7839 e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using aux_sym_2344
  refine ⟨x, aux_sym_2187, aux_lem_28218 (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end aux_sym_10004.C
