import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_15894 {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem aux_sym_3709 : AuxNs4973 := by
  intro ⟨hC, hA⟩ h_step_37608 h_step_54047 h_step_22483 h_step_23787 h_step_14129 h_step_9985 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.fld_2584
  obtain ⟨E, l, hL⟩ := h_step_23787 L Ω K t x ht hx B hB F y hy
  have hfin := h_step_14129 L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := h_step_9985 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, h_step_13865⟩ := h_step_22483 Ω F
  set A := aux_decl_224 K ({1, u} : Finset F) with hA'
  have dA : AuxNs111 L Ω F A := of_finset_lem_265 (finset_lem_56 u)
  have aux_sym_9478 : E A = aux_sym_3308 Ω {1, u} := (hL.cl _ (finset_lem_56 u)).1
  obtain ⟨c, ci, hc⟩ := aux_lem_15894 hfin
  choose Z h1 h2 h3 using hc
  have aux_sym_6589 : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.aux_decl_218 1 (u - aux_sym_2745 Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - aux_sym_2745 Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - aux_sym_2745 Ω (c n') := by
        simp only [aux_sym_2745, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have aux_sym_8036 : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => aux_sym_8036 n n' h (P.eq_zero_of_alg_hom_lem_28 hC.fld_124 ?_)
    have := P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (Or.inr (h2 n P p1).1.ge) (aux_sym_6589 n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (aux_sym_3308 Ω ({1, u} : Finset F)).aux_sym_377 := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (h_step_13865 u hm).2
  have aux_sym_8921 := hL.deg N hP.1
  have hg : 2 * (aux_sym_2928 Ω F : ℤ) ≤ (E N).aux_sym_377 := by have := hP.2; rw [aux_sym_8921] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).aux_sym_377.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6025, v1, v2, -, aux_sym_5719⟩ := h_step_54047 Ω F (E N) ((Finset.range k).biUnion Z)
  have aux_sym_1581 := hL.size N hP.1
  refine ⟨aux_sym_2348 (aux_decl_431 fun P : (Finset.range k).biUnion Z => l N P) ((aux_sym_2217 Ω (E N)).map aux_sym_6025), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.aux_lem_143 hP.1 dA j
  rw [aux_sym_9478] at e1
  have aux_sym_2809 := hP.1.add (dA.aux_lem_143 j)
  have hd' : (E (N + (j : ℚ) • A)).aux_sym_377 = (E N).aux_sym_377 + j * (aux_sym_3308 Ω ({1, u} : Finset F)).aux_sym_377 := by
    rw [e1, AuxNs84.aux_lem_25787, aux_eq_lem_16514]
  have hP' : AuxNs11 L t y B (N + (j : ℚ) • A) := ⟨aux_sym_2809, by
    rw [hL.deg _ aux_sym_2809, hd']
    have : 0 ≤ j * (aux_sym_3308 Ω ({1, u} : Finset F)).aux_sym_377 := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, aux_sym_5663⟩ := d2 ν U hI
  have := hC.fld_1753 Ω F (E (N + (j : ℚ) • A))
  have aux_sym_1384 : U = aux_sym_2217 Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have aux_sym_6133 : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.aux_sym_350 ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := aux_sym_5663 b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩ := h_step_54047 Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have aux_sym_4648 := aux_sym_9490 (by rw [hcard, sc, hd']; omega)
  rw [← aux_sym_1384] at aux_sym_3055 aux_sym_2416 aux_sym_4648
  obtain ⟨g1, g2⟩ := h_step_37608 L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => aux_sym_1581 P
  have aux_sym_5336 := linear_map_le_of_submodule_nnreal_lem hA ht ev hI.1 (by rw [aux_sym_4648]; exact g1) fun b v aux_sym_6589 =>
      (aux_lem_17924 fun P : s.biUnion Z => aux_sym_1581 P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [aux_sym_3055 v aux_sym_6589, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact aux_sym_6133 n P hn b v aux_sym_6589
  rw [aux_sym_4648, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => aux_sym_181 fun b => aux_sym_6360 (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at aux_sym_5336
  have aux_sym_5555 := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at aux_sym_5555
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - aux_sym_2745 Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have aux_sym_6527 : U ⊓ LinearMap.ker ev = aux_sym_2217 Ω (E N - aux_decl_448 Ω p) := by
    rw [aux_sym_2416, e1, hp, sum_prod_eq_of_finset_lem_12 hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ aux_sym_2217 Ω (E N - aux_decl_448 Ω p) ↔ p⁻¹ * φ ∈ aux_sym_2217 Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (aux_sym_6025 ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (aux_sym_2217 Ω (E N)).map aux_sym_6025 := by
    rw [Submodule.map_comp, aux_sym_6527]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have aux_sym_3657 := le_of_submodule_linear_map_lem_4 hA ht (ν' := aux_decl_431 fun P : (Finset.range k).biUnion Z => l N P)
    (aux_sym_6025 ∘ₗ LinearMap.mulLeft Ω p⁻¹) (of_submodule_nnreal_lem hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (of_submodule_nnreal_lem hA ht (h_step_37608 L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => aux_sym_1581 P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at aux_sym_3657; linarith
  · have m := (hq v).mp (aux_sym_6527 ▸ hv')
    refine (aux_lem_17924 fun P : (Finset.range k).biUnion Z => aux_sym_1581 P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.aux_decl_218 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.aux_decl_218 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.aux_sym_1014 hC.aux_sym_7194 q.1 q'.1, by
          rw [P.1.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.aux_lem_603 hC.aux_sym_7194).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := aux_sym_6589 n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.aux_sym_3120 Ω F P.1 0 _ _ (P.1.aux_lem_27824 zero_le_one q)
            (P.1.aux_sym_1816 hC.fld_124 (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := aux_sym_6133 n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hpP.1
      (aux_lem_6926 hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ aux_sym_2217 Ω (E N) ⊓ LinearMap.ker aux_sym_6025 := ⟨(hq v).mp (aux_sym_6527 ▸ hv'), h0⟩
    rw [v2, hC.fld_544 Ω F _ (by
      rw [aux_sym_5719, hcard, Finset.card_range]
      have : (E N).aux_sym_377 < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end aux_sym_5167.AuxNs6225.AuxNs4727
