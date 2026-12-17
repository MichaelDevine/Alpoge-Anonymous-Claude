import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly68
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq20
import Proofs.Submodule.TraceSubmoduleAlgHom2
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom16
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe2
import Proofs.MvPolynomial.MvpolyPolySubmodule22
import Proofs.IntermediateField.IntermediateFieldPolyIdealEq

set_option autoImplicit false
namespace aux_sym_9017.AuxNs1754
open IntermediateField Submodule Set Filter aux_sym_3135
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_8606 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem aux_sym_297 [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : aux_sym_2744 k O u i) :
    aux_sym_7730 u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (aux_sym_8037 (aux_sym_7916 d) (aux_sym_208 d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := AuxNs1754.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact aux_sym_303 d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem aux_sym_8600 {W : aux_sym_7879 k} (R : aux_sym_22 W) (L : Type) [Field L] [Algebra k L] [aux_sym_7723 k L] : AuxNs5948 aux_sym_8188 fun p => aux_sym_4713 (W L p) :=
  ⟨fun _ => aux_lem_12473, fun _ => aux_eq_lem_8509, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => aux_eq_lem_9732 h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => aux_eq_lem_8291 h.1 h.2⟩

theorem aux_lem_21176 [CharZero k] [Algebra.IsAlgebraic ℚ k] (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4978 : aux_sym_9017.auxDef_7272) {W : aux_sym_7879 k} (R : aux_sym_22 W) [g : aux_sym_7723 k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (aux_sym_6904 : G.FG) (aux_sym_3413 : H.FG) (S : Type) [Field S] [Algebra k S] [aux_sym_7723 k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : aux_sym_2744 k O u i) (un : AuxNs2909 O (u i)) (aux_sym_2211 : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (aux_sym_6060 : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (aux_sym_9827 : ∀ g ∈ H ⊔ M, u i * g ∈ O) (aux_sym_1573 : AuxNs5267.aux_sym_9203.aux_sym_8606 W u s G {r} (fun _ => H) M) :
    AuxNs5267.aux_sym_9203.aux_sym_8606 W w s (span k (aux_decl_375 φ G)) {r} (fun _ => span k (aux_decl_375 φ ((u i * ·) '' H))) (aux_decl_375 φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, aux_sym_208 d j.1⟩ := funext fun j => (hw j).2.symm
  have : aux_sym_7723 k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : aux_sym_7723 k (adjoin k (range u)) := AuxNs5267.aux_sym_9203.AuxNs1424.aux_lem_24298 u
  obtain ⟨⟨D, f, -⟩, -⟩ := aux_sym_7649 k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : aux_sym_2504 (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, aux_sym_4369⟩ := (aux_sym_4978 k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, aux_sym_9222⟩ := aux_sym_1070 O θ χ aux_sym_4369.1 aux_sym_4369.2.1 aux_sym_4369.2.2.1 aux_sym_4369.2.2.2 top
  have aux_sym_1403 := coeff_eq_of_poly_lem_40 (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, aux_sym_4369.1, aux_sym_4369.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc aux_sym_6904 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc aux_sym_3413 (u i) fun g m => aux_sym_9827 g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc aux_sym_6060 (u i) fun g m => aux_sym_9827 g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have aux_sym_6281 := aux_decl_21 φ hc (aux_sym_8600 R L) (aux_sym_8600 R S) (fun j => ⟨u j, aux_sym_208 d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := mvpoly_prime_ne_zero_lem_2 d.1.1 a.2
      exact ⟨P, Q, (aux_sym_297 d).2.2 Q (q _ O MvPolynomial.X_prime (aux_sym_297 d) o), e⟩)
    ((aux_lem_1227 _ θ).symm.trans ((congrArg _ aux_sym_1403.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((alg_hom_aeval_eq_lem_3 _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) aux_sym_1403.symm))).trans t2) aux_sym_9222
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, aux_sym_208 d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (aux_sym_2211.map_nonunit _ (Ne.isUnit n)))
  unfold aux_decl_375
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have h_step_24209 := aux_sym_6199 W R k L
  have aux_sym_9174 := aux_sym_6199 W R k S
  filter_upwards [aux_sym_1573, aux_sym_6281, h_step_24209.1, (aux_sym_6199 W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (aux_sym_6815 W R L L).2 σ u D fr, h_step_24209.2.2.1 _ (finite_range g₁), h_step_24209.2.2.1 _ (finite_range g₂), h_step_24209.2.2.1 _ (finite_range g₃),
    aux_sym_9174.2.2.1 _ (finite_range (φ ∘ a₁)), aux_sym_9174.2.2.1 _ (finite_range (φ ∘ a₂)), aux_sym_9174.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ aux_sym_8188), R.mem L θ, eventually_all.2 fun l => (aux_sym_8600 R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (aux_sym_8600 R L).mul (u i) (g₃ l)] with p aux_sym_1573 aux_sym_6281 ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li aux_sym_5555 b₁ b₂ b₃ c₁ c₂ c₃ hp h_step_49861 m₂ m₃ h_step_39265 C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := aux_sym_5555
  obtain ⟨C, hC⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p (aux_sym_5292 (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, aux_sym_8744, cs, aux_sym_9440, mu, ge⟩ := aux_sym_6281 (aux_sym_5292 (W k p)) hp (fun c => ⟨aux_sym_4713 _ c, alg_hom_eq_lem_114 c, alg_hom_eq_lem_114 c⟩) fr'.ind
    (algebraMap (aux_sym_5292 (W (adjoin k (range u)) p)) (aux_sym_5292 (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := aux_lem_27184 c
      exact ⟨aux_sym_4713 _ (algebraMap k _ c), (alg_hom_eq_lem_114 _).symm.trans (alg_hom_eq_lem_114 c)⟩)
    (fun j => ⟨aux_sym_4713 _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (alg_hom_eq_lem_114 _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, aux_eq_lem_10324 h_step_49861]) q) l, map_zero]
  have t : aux_sym_4713 (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have aux_sym_741 := aux_decl_511 (U := fun j => (aux_sym_4713 (W L p) (u j), aux_sym_4713 (W S p) (φ ⟨u j, aux_sym_208 d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans aux_lem_12473) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := aux_decl_348 (F := aux_sym_5292 (W k p)) aux_sym_8744 cs t aux_sym_741 (a := aux_sym_4713 (W L p) ∘ g₁) (b := aux_sym_4713 (W L p) ∘ g₂) (d := aux_sym_4713 (W L p) ∘ g₃) (d' := aux_sym_4713 (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := aux_sym_9440 (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := aux_sym_9440 (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := aux_sym_9440 (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (aux_sym_1573 C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := aux_iff_lem_1205.1 la
  exact ⟨x, m, q⟩

theorem aux_lem_11831 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4978 : aux_sym_9017.auxDef_7272) : aux_sym_9017.AuxNs3175 := by
  intro W R L σ _ _ _ _ _ u s r G H _ aux_sym_6904 aux_sym_3413 S _ _ _ O i φ w M d un _ aux_sym_2211
  have : Algebra.IsAlgebraic ℚ AuxNs5946.aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  exact aux_lem_21176 aux_sym_7649 aux_sym_4978 R u s r G H aux_sym_6904 aux_sym_3413 S O i φ w M d un aux_sym_2211

end aux_sym_9017.AuxNs1754
