module
public import Proofs.WittVector.WittMvpolyPolyDefs4

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : AuxStruct302 K A (aux_sym_384 dep → ℕ)} {D : ℕ} {n : aux_sym_384 dep → ℕ → A}


variable (p c) in
structure AuxNs4472 (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ) (n : aux_sym_384 dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.aux_sym_254 (shift p D)).G (AuxNs1472 p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : aux_sym_6144 p c D n = ∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem aux_sym_385 [DecidableEq ι] (T : AuxStruct4 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ aux_sym_8248 p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, aux_sym_8248 p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := aux_sym_8248 p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem aux_sym_788.aux_exists_lem_304 (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) : ∃ M ν, AuxNs4472 p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := aux_sym_385 (p := p) (aux_sym_6144 p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.aux_lem_2610 hc).aux_lem_7490 hc K M hM
  exact ⟨M, ν, hd, fun l i => h.aux_le_lem_6472 _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem AuxNs4472.aux_lem_4208 (g : AuxNs4472 p c F D n M ν) (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (β : aux_sym_384 dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.aux_sym_254 (shift p D)).G (auxDef_9519 p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := coeff_finsupp_eq_of_finset_lem_3 (c := c) hc (aux_eq_zero_lem_915 K) aux_lem_29437 aux_lem_824
    (F := F.aux_sym_254 (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.coeff_finsupp_mem_lem hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.aux_sym_254 _).mono (fun _ hs => AuxNs6119.aux_sym_9902 hs) h2

theorem AuxNs4472.lead (g : AuxNs4472 p c F D n M ν) (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (a : aux_sym_87 dep) :
    ∏ β : aux_sym_384 dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.aux_sym_254 (shift p D)).G (auxDef_9519 p a) := by
  have hy : ∀ β, n β D ∈ (F.aux_sym_254 (shift p D)).G (aux_sym_5268 p (Finsupp.single β 1)) := fun β =>
    (F.aux_sym_254 _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.finsupp_eq_lem_171 β 0)
  have key := (F.aux_sym_254 (shift p D)).sum_prod_of_finset_lem (R' := auxDef_9519 p) aux_lem_31566 (fun _ _ h => ⟨h.1, h.2.le⟩)
    aux_lem_12879 Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.aux_sym_254 _).aux_lem_26 aux_lem_31566 (hy β) _) fun β _ =>
      (F.aux_sym_254 _).aux_lem_8604 (R' := auxDef_9519 p) aux_lem_31566 (fun _ _ h => ⟨h.1, h.2.le⟩) aux_lem_12879 (hy β)
        (g.aux_lem_4208 h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem finset_prod_eq_lem_13 {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : aux_sym_384 dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem finset_prod_mem_lem_10 {S : (aux_sym_384 dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (h_step_42058 : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : aux_sym_384 dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [finset_prod_eq_lem_13 fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.prod_mem_of_finset_lem_3 hS _ fun l _ => F.prod_mem_of_finset_lem_3 hS _ fun i hi =>
      h_step_42058 l i (Finset.mem_Ico.1 hi).1)
    (F.prod_mem_of_finset_lem_5 _ fun l _ => F.prod_mem_of_finset_lem_5 _ fun i _ => hE l _))

theorem AuxNs4472.aux_sym_296 (g : AuxNs4472 p c F D n M ν) (h : aux_sym_788 p F D n) (hc : WittStruct2 p c) (z : ι → ℤ) :
    ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : aux_sym_384 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        wittFinsetCoeffDef_4 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.witt_finset_mem_lem_5 hc z, g.eq]
  simp only [map_prod, witt_eq_lem_11 (aux_eq_zero_lem_915 (A := A) K)]
  refine finset_prod_mem_lem_10 (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => wittFinsetCoeffDef_4 c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => witt_mem_of_submodule_lem (p := p) hc.zero
      (F.aux_mem_lem_2525 (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => witt_mem_of_submodule_lem_2 (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.aux_sym_254 (shift p D)).aux_lem_26 aux_lem_29437 (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.aux_le_lem_93 ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496
