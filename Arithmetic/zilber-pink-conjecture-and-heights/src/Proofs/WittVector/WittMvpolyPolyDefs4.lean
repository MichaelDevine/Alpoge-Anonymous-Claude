module
public import Proofs.WittVector.WittMvpolyPoly90
public import Proofs.Prime.PrimeFinsetFinsuppLt2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure aux_sym_788 (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ) (n : aux_sym_384 dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : aux_sym_384 dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_915 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : AuxStruct302 K A (aux_sym_384 dep → ℕ)} {D : ℕ} {n : aux_sym_384 dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_lem_26 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.aux_lem_26 aux_eq_lem_11701 (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_eq_zero_lem_14 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.aux_lem_26 β i _)

variable (p c) in
def aux_decl_489 (D : ℕ) (n : aux_sym_384 dep → ℕ → A) (β : aux_sym_384 dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, wittFinsetCoeffDef_4 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_eq_zero_lem_1983 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) (z : ℤ) :
    aux_decl_489 p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AuxStruct45 fun (m : ℕ) (w : aux_sym_384 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (finset_sum_le_lem_119 D β.1.2), hw.2⟩)
    (F.prod_mem_lem hR _ fun i _ => ?_)
  refine witt_mem_of_submodule_lem hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.aux_lem_26 β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem aux_sym_788.witt_finset_mem_lem (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * aux_decl_489 p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      aux_decl_489 p c D n β z = 1 := by
    rw [aux_decl_489, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact eq_of_witt_lem_5 hc (aux_eq_zero_lem_915 K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.aux_eq_zero_lem_14 β (i := i) (k := 0) (by omega)
  rw [h0, eq_of_witt_lem_9 hc.zero]

omit [Fintype ι] in
theorem aux_sym_788.witt_poly_eq_lem (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      wittFinsetCoeffDef_4 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      aux_lem_480 (S := K) hc.zero (aux_ne_zero_lem_663 (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    witt_finset_lem K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [witt_finset_lem K hc.zero (Nat.lt_succ_self _),
    h.aux_eq_zero_lem_14 β (i := D + k) (k := β.1.2) (by omega)]
  exact aux_lem_480 hc.zero (aux_ne_zero_lem_663 _)

variable (p) in
def shift (D : ℕ) : aux_sym_87 dep →+ (aux_sym_384 dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def aux_sym_1882 : Finset (Σ _ : aux_sym_384 dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem aux_lem_14466 {a : Σ _ : aux_sym_384 dep, ℕ} : a ∈ aux_sym_1882 dep ↔ a.2 ≤ a.1.1.2 := by
  rw [aux_sym_1882, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def aux_sym_6144 (D : ℕ) (n : aux_sym_384 dep → ℕ → A) : AuxStruct4 A dep :=
  ∏ a ∈ aux_sym_1882 dep, aux_sym_111 p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem aux_sym_788.finsupp_eq_lem_171 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) (e : ℕ) :
    n β (D + e) ∈ (F.aux_sym_254 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_mem_lem_656 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.aux_sym_254 (shift p D)).G (AuxNs1472 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.aux_sym_254 _).mono (fun _ hs => by rw [hs]; exact finsupp_lem_20 β hk) (h.finsupp_eq_lem_171 β _)

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.nil' (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem aux_sym_788.aux_lem_2610 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) : AuxNs1793 p (aux_sym_6144 p c D n) :=
  prod_mem_of_finset_lem_11 _ fun a _ => aux_lem_4025 hc (aux_eq_zero_lem_915 K) _ _ (h.nil' a.1 _)

theorem aux_sym_788.aux_le_lem_6472 (h : aux_sym_788 p F D n) (u : ι → ℕ) :
    submoduleCoeffDef p K (aux_sym_6144 p c D n) u ≤ (F.aux_sym_254 (shift p D)).G (AuxNs1472 p u) := by
  have hg : (F.aux_sym_254 (shift p D)).AuxNs427 (fun I => AuxNs1472 p (aux_sym_8248 p I)) (aux_sym_6144 p c D n) :=
    AuxStruct302.AuxNs427.aux_decl_100 (aux_lem_1111 aux_lem_29437) _
      fun a ha => aux_lem_24785 (aux_eq_zero_lem_915 K) aux_lem_29437 (h.aux_mem_lem_656 a.1 (aux_lem_14466.1 ha))
  rw [submoduleCoeffDef, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem aux_sym_788.witt_finset_mem_lem_5 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (z : ι → ℤ) :
    ev A dep (wittDef_21 p A z) (aux_sym_6144 p c D n) =
      ∏ β : aux_sym_384 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [aux_sym_6144, map_prod, aux_sym_1882, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [witt_eq_lem_11 (aux_eq_zero_lem_915 K), eq_of_witt_lem_13 hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem aux_sym_788.coeff_finsupp_mem_lem (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) (hl : 0 < dep β.1.1) :
    (aux_sym_6144 p c D n).coeff (Finsupp.single (aux_sym_379 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.aux_sym_254 (shift p D)).G (AuxNs6119 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : aux_sym_384 dep, ℕ) ∈ aux_sym_1882 dep := aux_lem_14466.2 le_rfl
  have key : (aux_sym_6144 p c D n).coeff _ - _ ∈ _ :=
    coeff_finsupp_eq_of_finset_lem_3 hc (aux_eq_zero_lem_915 K) aux_lem_29437 aux_lem_824 (aux_sym_1882 dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.aux_mem_lem_656 a.1 (aux_lem_14466.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨aux_sym_8036, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := aux_lem_14466.1 hk
  dsimp only
  split_ifs with h_step_2848
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := h_step_2848
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => aux_sym_8036 (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.aux_sym_254 _).mono (fun s hs => ?_) (h.finsupp_eq_lem_171 γ _)
    rw [hs, AuxNs6119, Finsupp.degree_single, ← he, ← hl']
    exact ⟨finsupp_lem_20 γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
