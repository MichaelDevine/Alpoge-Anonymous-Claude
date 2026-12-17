import Proofs.Valuation.ValuationSubmoduleLinearMap6

noncomputable section
namespace aux_sym_5167.AuxNs99
namespace AuxNs1342
open aux_sym_6463.V Module IsLocalRing IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem sum_eq_lem_574 {M : Type} [AddCommMonoid M] [Fintype ↥(aux_decl_481 W f)] (g : AuxNs5 L W → M) :
    ∑ᶠ V ∈ aux_decl_481 W f, g V = ∑ V : ↥(aux_decl_481 W f), g V.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem finrank_sum_eq_lem {k ι : Type} [Field k] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (h : ∀ i, FiniteDimensional k (M i)) :
    finrank k (∀ i, M i) = ∑ i, finrank k (M i) := Module.finrank_pi_fintype k

def linearMapDef_118 (c : AuxNs4263 W f) : aux_sym_2850 c →ₗ[ResidueField W] ((V : ↥(aux_decl_481 W f)) → V.1.auxDef_206) :=
  LinearMap.pi fun V => (aux_sym_2217 (c.E V.1)).subtype.comp (LinearMap.proj V)

variable [IsAlgClosed (ResidueField W)] [∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206]

theorem finrank_comap_le_of_lin_indep_lem (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)) (hN : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f)
    [Fintype ↥(aux_decl_481 W f)] {n : ℕ} (y : Fin n → ∀ V : AuxNs5 L W, V.auxDef_206) (hy : ∀ i, c.auxDef_9412 (y i))
    (hi : LinearIndependent (ResidueField W) fun i (V : aux_decl_481 W f) => y i V.1) :
    n ≤ finrank (ResidueField W) ((aux_sym_995 f N).comap (linearMapFinsetDef_3 c N hN)) := by
  let z : Fin n → aux_sym_2850 c := fun i V => ⟨y i V.1, (hy i).1 V.1 V.2⟩
  have hz : ∀ i, z i ∈ (aux_sym_995 f N).comap (linearMapFinsetDef_3 c N hN) := fun i b b' e => by
    rw [eq_of_finset_lem_63, eq_of_finset_lem_63]
    exact (hy i).2 b.1 b'.1 (hN _ b.2) (hN _ b'.2) e
  have h1 : LinearIndependent (ResidueField W) z := LinearIndependent.of_comp (linearMapDef_118 c) hi
  have h2 : LinearIndependent (ResidueField W)
      fun i => (⟨z i, hz i⟩ : ↥((aux_sym_995 f N).comap (linearMapFinsetDef_3 c N hN))) :=
    LinearIndependent.of_comp ((aux_sym_995 f N).comap (linearMapFinsetDef_3 c N hN)).subtype h1
  simpa using h2.fintype_card_le_finrank

variable [CharZero (ResidueField W)]

theorem comap_lem_5 (aux_sym_5952 : AuxNs1114) (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)) (hN : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f)
    [Fintype ↥(aux_decl_481 W f)] (hd : ∀ V ∈ aux_decl_481 W f, 2 * V.g - 1 + (N.card : ℤ) ≤ (c.E V).degree) :
    (finrank (ResidueField W) ((aux_sym_995 f N).comap (linearMapFinsetDef_3 c N hN)) : ℤ) + ∑ V : ↥(aux_decl_481 W f), (V.1.g - 1) + N.card ≤
      ∑ V : ↥(aux_decl_481 W f), (c.E V.1).degree + (N.image fun b => b.aux_decl_367 f).card := by
  have hr : LinearMap.range (linearMapFinsetDef_3 c N hN) ⊔ aux_sym_995 f N = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup_left ?_
    refine aux_lem_9575 aux_sym_5952 c N hN Set.univ (fun V hV _ => ?_) v fun b hb => absurd (Set.mem_univ _) hb
    have h1 := hd V hV
    have h2 := Finset.card_filter_le N fun b => b.1 = V
    omega
  have h1 := aux_decl_297 (linearMapFinsetDef_3 c N hN) (aux_sym_995 f N) hr
  have h2 := finrank_card_le_of_finset_lem_4 f N
  have h3 : finrank (ResidueField W) (↥N → ResidueField W) = N.card := by simp
  have h4 : finrank (ResidueField W) (aux_sym_2850 c) = ∑ V : ↥(aux_decl_481 W f), aux_sym_284 (c.E V.1) :=
    finrank_sum_eq_lem (fun V : ↥(aux_decl_481 W f) => ↥(aux_sym_2217 (c.E V.1))) fun _ => inferInstance
  have h5 : ((∑ V : ↥(aux_decl_481 W f), aux_sym_284 (c.E V.1) : ℕ) : ℤ) + ∑ V : ↥(aux_decl_481 W f), (V.1.g - 1) =
      ∑ V : ↥(aux_decl_481 W f), (c.E V.1).degree := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    have a := hd V.1 V.2
    have e : V.1.g = aux_sym_2928 (ResidueField W) V.1.auxDef_206 := rfl
    have := (aux_sym_5952 (ResidueField W) V.1.auxDef_206).1 (c.E V.1) (by omega)
    omega
  omega

end AuxNs1342
open AuxNs1342 aux_sym_6463.V Module IsLocalRing IntermediateField
open scoped Classical

theorem aux_lem_6997 (h : AuxStruct256) : auxDef_12644 := by
  intro K L _ _ _ _ _ _ W hW f hf c N hN
  obtain ⟨hA, hC, hV, -⟩ := h.basic K L W hW
  have := fun V : AuxNs5 L W => (hV V).1
  have : Fintype ↥(aux_decl_481 W f) := (h.closure K L W hW f hf).1.fintype
  obtain ⟨hS, ⟨p, -, aux_sym_2382, pE⟩, hT⟩ := h.sections K L W hW f hf
  have hF := (h.frame K L W hW f hf).1
  have tr : ∀ V ∈ aux_decl_481 W f, Transcendental (ResidueField W) (V.aux_sym_27 f) := fun V hm => ((hV V).2.2.1 f).1 hm
  have pd : ∀ V ∈ aux_decl_481 W f, (p.E V).degree = finrank (ResidueField W)⟮V.aux_sym_27 f⟯ V.auxDef_206 := fun V hm => by
    rw [pE V hm, finrank_eq_lem_58 (tr V hm)]
  have p1 : ∀ V ∈ aux_decl_481 W f, 1 ≤ (p.E V).degree := fun V hm => by
    rw [pd V hm]
    have := aux_lem_9664 (tr V hm)
    exact_mod_cast finrank_pos
  have aux_sym_6886 : ∑ V : ↥(aux_decl_481 W f), (p.E V.1).degree = p.D.degree := by
    rw [aux_sym_2382, finrank_eq_lem_58 hf, ← hF, sum_eq_lem_574, Nat.cast_sum]
    exact Finset.sum_congr rfl fun V _ => pd V.1 V.2
  obtain ⟨n, n0, hn⟩ : ∃ n : ℤ, 0 ≤ n ∧ ∀ V ∈ aux_decl_481 W f, 2 * V.g - 1 + (N.card : ℤ) - (c.E V).degree ≤ n := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun V : ↥(aux_decl_481 W f) =>
      2 * V.1.g - 1 + (N.card : ℤ) - (c.E V.1).degree).bddAbove
    exact ⟨max m 0, le_max_right _ _, fun V hm' => (hm ⟨⟨V, hm'⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨d, -, aux_sym_6630, aux_sym_6275⟩ := hT c p n
  have de : ∀ V, (d.E V).degree = (c.E V).degree + n * (p.E V).degree := fun V => by
    rw [aux_sym_6275, map_add, map_zsmul, smul_eq_mul]
  have aux_sym_4684 : d.D.degree = c.D.degree + n * p.D.degree := by rw [aux_sym_6630, map_add, map_zsmul, smul_eq_mul]
  have h1 := comap_lem_5 h.aux_sym_5969 d N hN fun V hm => by
    have a := hn V hm
    have b := mul_le_mul_of_nonneg_left (p1 V hm) n0
    rw [de]
    linarith
  obtain ⟨e, -, -, aux_sym_1143, aux_sym_4847⟩ := h.lattice K L W hW f hf (aux_sym_2217 d.D) inferInstance
  have he : ∀ i, AuxNs1362 W.toSubring e (e i) := fun i =>
    ⟨Pi.single i 1, fun j => by
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _, by simp [Pi.single_apply]⟩
  have h2 := finrank_comap_le_of_lin_indep_lem d N hN (fun i V => V.aux_sym_27 (e i))
    (fun i => ((hS d).2 (e i) ((aux_sym_4847 _).1 (he i)).1 ((aux_sym_4847 _).1 (he i)).2).2) aux_sym_1143
  have h3 := aux_sym_2536 d.D
  have h4 : ∑ V : ↥(aux_decl_481 W f), (d.E V.1).degree =
      ∑ V : ↥(aux_decl_481 W f), (c.E V.1).degree + n * p.D.degree := by
    rw [← aux_sym_6886, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ => de V.1
  have h5 : (aux_sym_284 d.D : ℤ) ≤ finrank (ResidueField W) ((aux_sym_995 f N).comap (linearMapFinsetDef_3 d N hN)) := by exact_mod_cast h2
  rw [sum_eq_lem_574, sum_eq_lem_574]
  linarith

end aux_sym_5167.AuxNs99
