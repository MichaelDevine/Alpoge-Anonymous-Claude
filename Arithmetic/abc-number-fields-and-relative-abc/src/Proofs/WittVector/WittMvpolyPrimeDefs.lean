module
public import Proofs.WittVector.WittMvpolyPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : AuxStruct302 K A (aux_sym_384 dep → ℕ)} {D : ℕ} {n : aux_sym_384 dep → ℕ → A}

variable (p c) in
structure AuxNs4472 (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ) (n : aux_sym_384 dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.aux_sym_254 (shift p D)).G (AuxNs1472 p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : aux_sym_6144 p c D n = ∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem aux_sym_385 [DecidableEq ι] (T : AuxStruct4 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ aux_sym_8248 p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => aux_sym_8248 p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem aux_sym_788.aux_exists_lem_304 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) : ∃ M ν, AuxNs4472 p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := aux_sym_385 (p := p) (aux_sym_6144 p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.aux_lem_2610 hc).aux_lem_7490 hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.aux_le_lem_6472 _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem AuxNs4472.aux_lem_4208 (g : AuxNs4472 p c F D n M ν) (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.aux_sym_254 (shift p D)).G (auxDef_9519 p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := coeff_finsupp_eq_of_finset_lem_3 hc (aux_eq_zero_lem_915 K) aux_lem_29437 aux_lem_824 (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.aux_sym_254 _).mono (fun _ => AuxNs6119.aux_sym_9902) ?_
  simpa using sub_mem (h.coeff_finsupp_mem_lem hc β hl) h1

theorem AuxNs4472.lead (g : AuxNs4472 p c F D n M ν) (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (a : aux_sym_87 dep) :
    ∏ β : aux_sym_384 dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.aux_sym_254 (shift p D)).G (auxDef_9519 p a) := by
  have hle : ∀ a s : aux_sym_87 dep, auxDef_9519 p a s → aux_sym_5268 p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.aux_sym_254 (shift p D)).G (aux_sym_5268 p (Finsupp.single β 1)) := fun β =>
    (F.aux_sym_254 _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.finsupp_eq_lem_171 β 0)
  have := (F.aux_sym_254 (shift p D)).sum_prod_of_finset_lem aux_lem_31566 hle aux_lem_12879 Finset.univ
    (fun β _ => (F.aux_sym_254 _).aux_lem_26 aux_lem_31566 (hn β) (a β))
    fun β _ => (F.aux_sym_254 _).aux_lem_8604 aux_lem_31566 hle aux_lem_12879 (hn β) (g.aux_lem_4208 h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem finset_prod_eq_lem_13 {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : aux_sym_384 dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨aux_sym_379 a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem AuxNs4472.aux_sym_296 (g : AuxNs4472 p c F D n M ν) (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (z : ι → ℤ) :
    ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : aux_sym_384 dep, ∏ k ∈ Finset.range (β.1.2 + 1), wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := aux_lt_lem_18 (p := p)
  have aux_sym_10764 : ∀ w w' : aux_sym_384 dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => wittFinsetCoeffDef_4 c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : aux_sym_384 dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [finset_prod_eq_lem_13 fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (wittDef_21 p A z) (aux_sym_6144 p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => witt_eq_lem_11 (aux_eq_zero_lem_915 K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_of_finset_lem_5 _ fun l _ => F.prod_mem_of_finset_lem_5 _ fun i _ =>
      witt_mem_of_submodule_lem hc.zero (F.aux_mem_lem_2525 (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_mem_of_finset_lem_3 aux_sym_10764 _ fun l _ => F.prod_mem_of_finset_lem_3 aux_sym_10764 _ fun i hi => ?_
    refine witt_mem_of_submodule_lem_2 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.aux_mem_lem_2525 (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact aux_sym_10764 _ _ (hs.aux_le_lem_93 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.witt_finset_mem_lem_5 hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => aux_sym_10764 w w' hw) h4 h3

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
