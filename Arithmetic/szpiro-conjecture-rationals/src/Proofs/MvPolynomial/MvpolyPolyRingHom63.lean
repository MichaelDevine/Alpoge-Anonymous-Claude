module
public import Proofs.NumberField.NumberFieldMvpolyRingHom14

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs239 MvPolynomial
namespace AuxNs4621

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def aux_sym_203 (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem aux_eq_lem_14651 (a : ι → Fin (b + 1)) (j : ι) : aux_sym_203 γ a (.inr j) = a j := by
  classical
  simp [aux_sym_203, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem mvpoly_prod_eq_lem_4 (a : ι → Fin (b + 1)) :
    (monomial (aux_sym_203 γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [aux_sym_203, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def mvpolySumDef_17 (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem card_sum_le_lem_68 {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    mvpolyCoeffSumDef_18 (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc mvpolyCoeffSumDef_18 (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem of_card_lem_53 {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    aux_sym_388 (n * b + 1) (mvpolySumDef_17 e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : mvpolySumDef_17 e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + aux_sym_203 γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, mvpoly_prod_eq_lem_4]
    rw [h]
    refine (card_sum_le_lem_68 _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem eq_of_mvpoly_coeff_lem_4 (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (aux_sym_203 Empty a)) :
    aux_sym_9076 c (mvpolySumDef_17 e) = P := by
  classical
  have inj : Function.Injective (aux_sym_203 Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← aux_eq_lem_14651 (γ := Empty) a j, h, aux_eq_lem_14651])
  have sub : P.support ⊆ Finset.univ.image (aux_sym_203 Empty : (ι → Fin (b + 1)) → _) := fun v aux_sym_6589 => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ aux_sym_6589).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact aux_eq_lem_14651 _ j
  calc aux_sym_9076 c (mvpolySumDef_17 e)
      = ∑ a : ι → Fin (b + 1), monomial (aux_sym_203 Empty a) (P.coeff (aux_sym_203 Empty a)) := by
        rw [mvpolySumDef_17, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, mvpoly_prod_eq_lem_4]
        simp [aux_sym_9076]
    _ = ∑ v ∈ Finset.univ.image (aux_sym_203 Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ aux_sym_6589 => by rw [notMem_support_iff.1 aux_sym_6589, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem coeff_le_of_mvpoly_lem_32 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases aux_sym_6589 : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) aux_sym_6589).trans h.2
  · rw [notMem_support_iff.1 aux_sym_6589]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def auxDef_48 (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem coeff_lem_10 (g : ℕ → R) (n k : ℕ) : (auxDef_48 g n).coeff k = if k < n then g k else 0 := by
  simp only [auxDef_48, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem poly_lem_10 (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + auxDef_48 g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [coeff_lem_10, if_neg (not_lt.2 hm)])

theorem eq_of_ring_hom_lem_172 (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (auxDef_48 g n).map f = auxDef_48 g' n := by
  ext k
  rw [Polynomial.coeff_map, coeff_lem_10, coeff_lem_10]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem aux_lem_29782 (hg : ∀ k, aux_sym_388 m (g k)) (h : n ≤ m) : AuxNs4315 m (auxDef_48 g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [coeff_lem_10, if_neg (by omega)]
  · rw [coeff_lem_10]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem poly_lem_49 (hg : ∀ k, aux_sym_388 m (g k)) (h : n ≤ m) :
    AuxNs4315 m (Polynomial.X ^ n + auxDef_48 g n) := by
  have e : Polynomial.X ^ n + auxDef_48 g n = auxDef_48 (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_lem_10, coeff_lem_10]
    split_ifs <;> first | omega | simp
  rw [e]
  refine aux_lem_29782 (fun k => ?_) h
  change aux_sym_388 m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : mvpolyCoeffSumDef_18 (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      card_sum_le_lem_68 fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure AuxNs38 (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  aux_sym_4184 : B → Φ
  rk : B → Fin (s + 1)
  aux_sym_1674 : Fin (b + 1)
  fld_2732 : Φ → Fin (b + 1)
  aux_sym_10494 : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem aux_lem_1920 [Finite Φ] [Finite B] : Finite (AuxNs38 Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.aux_sym_4184, σ.rk, σ.aux_sym_1674, σ.fld_2732)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def mvpolyDef_249 (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (auxDef_35 Φ B s b ⊕ Fin s) ℤ :=
  mvpolySumDef_17 fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def AuxNs38.aux_decl_200 (σ : AuxNs38 Φ B s b) : AuxNs400 (auxDef_35 Φ B s b) s Φ B where
  dl := mvpolyDef_249 B s b (.inl false) 0
  W := Polynomial.X ^ (σ.aux_sym_1674 : ℕ) + auxDef_48 (mvpolyDef_249 B s b (.inl true)) σ.aux_sym_1674
  el f := auxDef_48 (mvpolyDef_249 B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.fld_2732 f : ℕ) + auxDef_48 (mvpolyDef_249 B s b (.inr (f, true))) (σ.fld_2732 f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := mvpolySumDef_17 fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  aux_sym_4184 := σ.aux_sym_4184
  monic := ⟨poly_lem_10 _ _, fun _ => poly_lem_10 _ _⟩
  aux_sym_8621 β := Nat.lt_succ_iff.1 (σ.rk β).2
  aux_sym_10494 := σ.aux_sym_10494
  step := σ.step

theorem AuxNs38.aux_lem_15400 (σ : AuxNs38 Φ B s b) : AuxNs4843 ((s + 1) * b + 1) σ.aux_decl_200 := by
  have coeff : ∀ j k, aux_sym_388 ((s + 1) * b + 1) (mvpolyDef_249 (Φ := Φ) B s b j k) := fun j k =>
    of_card_lem_53 (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, poly_lem_49 (coeff _) ((Nat.lt_succ_iff.1 σ.aux_sym_1674.2).trans hb),
    fun _ => aux_lem_29782 (coeff _) hb,
    fun f => poly_lem_49 (coeff _) ((Nat.lt_succ_iff.1 (σ.fld_2732 f).2).trans hb),
    fun _ => of_card_lem_53 (by simp) _⟩

def aux_sym_5172 (𝓜 : AuxNs400 Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def aux_decl_430 (b : ℕ) (𝓜 : AuxNs400 Empty s Φ B) : auxDef_35 Φ B s b → ℤ :=
  Sum.elim (fun q => ((aux_sym_5172 𝓜 q.1).coeff q.2.1).coeff (aux_sym_203 Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (aux_sym_203 Empty q.2)

variable {X : ℕ} {𝓜 : AuxNs400 Empty s Φ B}

theorem coeff_lem_55 (h : auxDef_2551 X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : aux_sym_270 X b ((aux_sym_5172 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [aux_sym_5172, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [mvpolyCoeffSumDef_18]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem coeff_eq_lem_97 (h : auxDef_2551 X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    aux_sym_9076 (aux_decl_430 b 𝓜) (mvpolyDef_249 B s b j k) = (aux_sym_5172 𝓜 j).coeff k :=
  eq_of_mvpoly_coeff_lem_4 _ (coeff_lem_55 h j k).1 fun a => by
    simp only [aux_decl_430, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem poly_eq_lem_180 (h : auxDef_2551 X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (aux_sym_5172 𝓜 j).Monic)
    (hd : (aux_sym_5172 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (aux_sym_5172 𝓜 j).natDegree + auxDef_48 (mvpolyDef_249 B s b j) (aux_sym_5172 𝓜 j).natDegree).map
      (aux_sym_9076 (aux_decl_430 b 𝓜)) = aux_sym_5172 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    eq_of_ring_hom_lem_172 _ (g := mvpolyDef_249 B s b j) (g' := fun k => (aux_sym_5172 𝓜 j).coeff k) (n := (aux_sym_5172 𝓜 j).natDegree)
      fun k hk => coeff_eq_lem_97 h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def aux_decl_985 (h : auxDef_2551 X b 𝓜) : AuxNs38 Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  aux_sym_4184 := 𝓜.aux_sym_4184
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.aux_sym_8621 β)⟩
  aux_sym_1674 := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  fld_2732 f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  aux_sym_10494 := 𝓜.aux_sym_10494
  step := 𝓜.step

theorem aux_lem_24333 (h : auxDef_2551 X b 𝓜) : AuxNs3351 (aux_decl_985 h).aux_decl_200 (aux_decl_430 b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(coeff_eq_lem_97 h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    poly_eq_lem_180 h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(eq_of_ring_hom_lem_172 _ (g := mvpolyDef_249 B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => coeff_eq_lem_97 h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      poly_eq_lem_180 h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => eq_of_mvpoly_coeff_lem_4 _ (h.2.2.2 β).1 fun _ => rfl⟩

end AuxNs4621
open AuxNs4621

theorem aux_lem_26298 : auxDef_14214 := by
  intro Φ B _ _ s b
  haveI := aux_lem_1920 (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range AuxNs38.aux_decl_200, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨aux_decl_985 h, rfl⟩, aux_decl_430 b 𝓜, aux_lem_24333 h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.aux_lem_15400
  · rintro (q | q)
    · exact coeff_le_of_mvpoly_lem_32 (coeff_lem_55 h q.1 q.2.1) _
    · exact coeff_le_of_mvpoly_lem_32 (h.2.2.2 q.1) _

end aux_sym_5167.aux_sym_10678.AuxNs6472
