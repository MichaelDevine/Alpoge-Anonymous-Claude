import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero20
import Proofs.MvPolynomial.MvpolyPolyMatrix174
import Proofs.Valuation.ValuationPolyComplexLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.K.R
open MvPolynomial Matrix Function AuxNs924 P
variable {R n : ℕ} {β σ τ : Type} [AuxNs165 ℂ β] [Fintype σ] [Fintype τ]
instance {b : aux_sym_6058 R} : aux_sym_5171 complexDef_579 (aux_sym_10768 b) := aux_sym_5849.aux_lem_23891.aux_sym_10768 b
theorem complex_lem_306 {a : σ → ℂ} {c : β} (h : aux_sym_9152 ℂ n a c) (x) : aux_sym_8586 n a (AuxNs165.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [aux_lem_29793] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[aux_sym_4014] ℂ) t = ev (a, t) (map (algebraMap aux_sym_4014 ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra aux_sym_4014 B] [CommRing C] [Algebra aux_sym_4014 C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem aux_lem_32763 (h : aux_sym_8586 n a c) (l : n ≤ R) : aux_sym_8586 R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => aux_sym_2248 (q.2.1 i) l, q.2.2⟩
theorem aux_iff_lem_2065 {ψ : B →ₐ[aux_sym_4014] C} (i : Injective ψ) : aux_sym_8586 n (ψ ∘ a) (ψ c) ↔ aux_sym_8586 n a c := exists_congr fun p => by
  rw [(alg_hom_aeval_eq_of_mvpoly_lem_11 ψ a p).1, (alg_hom_aeval_eq_of_mvpoly_lem_11 ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : aux_sym_6058 R) (s : Fintype.card σ ≤ R)
include b s
theorem aux_decl_367 (aux_sym_407 : auxDef_9569) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : aux_sym_7604 R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ aux_sym_4014, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, aux_sym_8586 R a (c x)) (P : MvPolynomial (σ ⊕ τ) aux_sym_4014)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | AuxNs30 (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨s⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h).comp
  have := fun x => (aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) (alg_hom_complex_of_mvpoly_lem b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[aux_sym_4014] ℂ) t)
  have D : aux_sym_7604 (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[aux_sym_4014] ℂ) (w.2 (.inr x)) = 0 :=
    aux_sym_10488 (aux_sym_10768 b) 12
  obtain ⟨J, g, le, k⟩ := aux_lem_1556 (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[aux_sym_4014] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((aux_sym_407 Unit (σ ⊕ τ) _ _ () (aux_sym_5053 b 12) (aux_sym_5 (aux_sym_10768 b) _ 12) (aux_sym_5 (aux_sym_10768 b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine ideal_mem_of_mvpoly_alg_hom_lem_3 (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨aux_sym_2248 y' (aux_sym_7019 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : aux_sym_7604 R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ aux_sym_4014, AuxNs30 (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨s⟩
  have c : aux_sym_2733 (aux_sym_10768 b) (Fintype.card P.support) 2 := ⟨(card_le_of_mvpoly_lem_16 d).1.trans (aux_sym_5 (aux_sym_10768 b) _ 2)⟩
  have := fun m x => (⟨(card_le_of_mvpoly_lem_16 d).2 m x⟩ : aux_sym_2733 (aux_sym_10768 b) _ 0)
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h).comp
  obtain ⟨κ, u, v⟩ := (aux_lem_5139 (aux_sym_5053 b 2) (complex_le_of_card_lem c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (aux_lem_13039 (aux_sym_10488 (aux_sym_10768 b) 14) (aux_sym_7019 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨aux_sym_5606 _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [aux_sym_8505 (v (⟨m, o⟩, ())) (aux_sym_7019 17 2 R).le, aux_sym_738 (aux_sym_105 (aux_sym_5053 b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap aux_sym_4014 ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem aux_lem_18 (fl : complexDef_177) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ aux_sym_4014)} (h : ∀ i j, AuxNs30 R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, aux_sym_1701 R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap aux_sym_4014 ℂ)) *ᵥ (map (algebraMap aux_sym_4014 ℂ) ∘ x) = fun i => map (algebraMap aux_sym_4014 ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap aux_sym_4014 ℂ))) b s t (fun i j => aux_lem_29793.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact aux_sym_6495 V (L.toSubfield.comap (algebraMap aux_sym_4014 ℂ)) (fun i j a => c _ (aux_sym_2284 _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end aux_sym_4729.K.R
