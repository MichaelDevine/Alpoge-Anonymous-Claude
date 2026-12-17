module
public import Proofs.WittVector.WittMvpolyPoly14
public import Proofs.Prime.PrimeFinsetFinsuppLt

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
theorem aux_eq_zero_lem_915 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : AuxStruct302 K A (aux_sym_384 dep → ℕ)} {D : ℕ} {n : aux_sym_384 dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_lem_26 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) (i s : ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.aux_lem_26 aux_eq_lem_11701 (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_eq_zero_lem_14 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.aux_lem_26 β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def aux_decl_489 (D : ℕ) (n : aux_sym_384 dep → ℕ → A) (β : aux_sym_384 dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, wittFinsetCoeffDef_4 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_eq_zero_lem_1983 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) (z : ℤ) :
    aux_decl_489 p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AuxStruct45 fun (m : ℕ) (w : aux_sym_384 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (finset_sum_le_lem_119 D β.1.2), hw.2⟩) (F.prod_mem_lem hR _ fun i _ => ?_)
  refine witt_mem_of_submodule_lem hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.aux_lem_26 β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem aux_sym_788.witt_finset_mem_lem (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * aux_decl_489 p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.aux_eq_zero_lem_14 β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, eq_of_witt_lem_9 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, aux_decl_489, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact eq_of_witt_lem_5 hc (aux_eq_zero_lem_915 K) (h.nil β i) _

omit [Fintype ι] in
theorem aux_sym_788.witt_poly_eq_lem (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      wittFinsetCoeffDef_4 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using aux_lem_480 (S := K) hc.zero (aux_ne_zero_lem_663 (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, witt_finset_lem K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [witt_finset_lem K hc.zero (Nat.lt_succ_self _), h.aux_eq_zero_lem_14 β (by omega)]
      exact aux_lem_480 hc.zero (aux_ne_zero_lem_663 _)

variable (p) in
def shift (D : ℕ) : aux_sym_87 dep →+ (aux_sym_384 dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def aux_sym_1882 : Finset (Σ _ : aux_sym_384 dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem aux_lem_14466 {a : Σ _ : aux_sym_384 dep, ℕ} : a ∈ aux_sym_1882 dep ↔ a.2 ≤ a.1.1.2 := by
  simp [aux_sym_1882]

variable (p c) in
def aux_sym_6144 (D : ℕ) (n : aux_sym_384 dep → ℕ → A) : AuxStruct4 A dep :=
  ∏ a ∈ aux_sym_1882 dep, aux_sym_111 p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem aux_sym_788.finsupp_eq_lem_171 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) (e : ℕ) :
    n β (D + e) ∈ (F.aux_sym_254 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]

omit [Fintype ι] [CharP K p] in
theorem aux_sym_788.aux_mem_lem_656 (h : aux_sym_788 p F D n) (β : aux_sym_384 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.aux_sym_254 (shift p D)).G (AuxNs1472 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.aux_sym_254 _).mono (fun _ hs => hs ▸ finsupp_lem_20 β hk) (h.finsupp_eq_lem_171 β _)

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
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem aux_sym_788.witt_finset_mem_lem_5 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (z : ι → ℤ) :
    ev A dep (wittDef_21 p A z) (aux_sym_6144 p c D n) =
      ∏ β : aux_sym_384 dep, ∏ k ∈ Finset.range (β.1.2 + 1), wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [aux_sym_6144, map_prod, aux_sym_1882, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [witt_eq_lem_11 (aux_eq_zero_lem_915 K), eq_of_witt_lem_13 hc.zero β.2 _ (h.nil β _), e]

theorem aux_sym_788.coeff_finsupp_mem_lem (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) (hl : 0 < dep β.1.1) :
    (aux_sym_6144 p c D n).coeff (Finsupp.single (aux_sym_379 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.aux_sym_254 (shift p D)).G (AuxNs6119 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := coeff_finsupp_eq_of_finset_lem_3 hc (aux_eq_zero_lem_915 K) aux_lem_29437 aux_lem_824 (aux_sym_1882 dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.aux_mem_lem_656 a.1 (aux_lem_14466.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : aux_sym_384 dep, ℕ) ∈ aux_sym_1882 dep := aux_lem_14466.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨aux_sym_8036, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := aux_lem_14466.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, aux_sym_7719⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have h_step_55275 : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => aux_sym_8036 (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, h_step_55275])
  refine (F.aux_sym_254 _).mono ?_ (h.finsupp_eq_lem_171 γ _)
  rintro s rfl
  refine ⟨by rw [← aux_sym_7719, ← he]; exact finsupp_lem_20 γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
