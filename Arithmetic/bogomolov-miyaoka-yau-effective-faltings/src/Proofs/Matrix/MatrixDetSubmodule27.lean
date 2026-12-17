import Proofs.Derivation.DerivationMatrixSubmoduleEq4
import Proofs.Matrix.MatrixDetSubfield
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77

open Module AuxNs6291 aux_sym_170 AuxNs96 AuxStruct29 AuxNs5946 Filter

variable {g s M N : ℕ}

theorem aux_sym_2427.aux_lem_180 (aux_sym_7413 : aux_sym_170.AuxNs263) (aux_sym_1771 : subfieldDef_8) {K : Type} [Field K] (z : aux_sym_2427 K g s M) :
    AuxNs3956 ⊤ (fun τ => (z.map τ.φ).aux_sym_3360 τ.v) ∧ AuxNs3956 ⊤ (fun τ => (z.map τ.φ).aux_sym_5474 τ.v) ∧
      AuxNs3956 ⊤ fun τ => (z.map τ.φ).aux_sym_204 τ.v := by
  have al := aux_sym_7413.alg K ⊤
  have aux_sym_1403 := aux_sym_7413.mon K ⊤
  have tr := aux_sym_7413.trop K ⊤
  have hw (w) := (aux_sym_1771 K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : aux_sym_9507 ⊤ fun τ => aux_decl_24 (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (MatrixDetNs46.of_matrix_lem_376 _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      aux_sym_87 ⊤ fun τ => aux_decl_215 τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    aux_sym_1403.inv _ (aux_sym_1403.sup _ _ fun j => aux_sym_1403.mul _ _ (aux_sym_1403.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (aux_sym_7413.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (aux_sym_7413.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (aux_sym_1403.sup _ _ fun a => aux_sym_1403.mul _ _
      (aux_sym_7413.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (aux_sym_1403.prod _ _ _ fun _ _ => aux_sym_1403.mul _ _ (aux_sym_1403.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : AuxStruct41) (h_step_53197 : auxDef_9735) (aux_sym_7413 : aux_sym_170.AuxNs263) (sp : AuxNs96.AuxNs263) (re : AuxNs315) (aux_sym_6979 : AuxNs395) (aux_sym_9982 : AuxNs73)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {t : Ω} (hB : AuxNs311 L t)
  {D : AuxNs6173 Ω F g s M} (h : D.aux_sym_7050 N)
include k h_step_53197 aux_sym_7413 sp re aux_sym_6979 aux_sym_9982 hB h

theorem aux_lem_5392 (β : aux_sym_3292 L t) : D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ aux_sym_2928 Ω F := h.aux_sym_2928 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : aux_sym_7835 β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [eq_of_valuation_nnreal_lem_22, this]
  have aux_sym_10648 {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      aux_sym_2804 (aux_sym_7835 β.1) (aux_sym_5600 D.Q f) (wt (aux_sym_7835 β.1) D.aux_sym_10417.b D.aux_sym_10417.ξ w) a = aux_sym_5384 D.X w β.1 (∑ i, a i • f i) :=
    (((aux_sym_6979 Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.aux_sym_3124.mono h1) h.aux_sym_7090 hf).2.2 (aux_sym_7835 β.1)).2 (of_valuation_nnreal_lem_2 _) hu a).symm.trans
      (h_step_53197 L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.aux_sym_6983 L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← AuxNs420.finrank_eq_lem hon he, ← h.aux_sym_2928, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := aux_sym_9982 L Ω F t hB hg C β _ e η hη he hon
  rw [AuxNs409.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : detISupProdDef (aux_sym_7835 β.1) (aux_sym_5600 D.Q e) (wt (aux_sym_7835 β.1) D.aux_sym_10417.b D.aux_sym_10417.ξ 32) = 1 := by
    refine ((aux_sym_7413.aux_sym_3781 Ω _ _ (aux_sym_7835 β.1) _ _ (of_valuation_nnreal_lem_2 _) fun j =>
      (h.aux_ne_zero_lem_974 _ aux_sym_6979 (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [aux_sym_10648 (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.aux_le_lem_2252 (aux_sym_7835 β.1) k.aux_sym_5632 re aux_sym_6979 aux_sym_7413.aux_sym_6674 (of_valuation_nnreal_lem_2 _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, aux_sym_10106⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, aux_sym_10106⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := sum_eq_lem_763 h.p ha.1
    obtain ⟨a', rfl⟩ := sum_eq_lem_763 h.p ha'.1
    obtain ⟨c, rfl⟩ := sum_eq_lem_763 h.q hc.1
    exact ⟨a, a', c, (aux_sym_10648 (by omega) (by omega) _ (AuxNs146.aux_sym_208 h.p) a).trans_le ha.2,
      (aux_sym_10648 (by omega) (by omega) _ (AuxNs146.aux_sym_208 h.p) a').trans_le ha'.2,
      (aux_sym_10648 (by omega) (by omega) _ (AuxNs146.aux_sym_208 h.q) c).trans_le hc.2, e⟩
  rw [((aux_sym_6979 Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.aux_sym_3124 h.aux_sym_7090 hmem).2.1 _ γ).1,
    ((aux_sym_7413.aux_sym_6674 Ω _ _ (aux_sym_5600 D.Q e)).2 (aux_sym_7835 β.1) _ fun j => (h.aux_sym_1698 _ aux_sym_6979 (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((aux_sym_7835 β.1).pos h0) h4)).trans h1

theorem aux_sym_3431 (no : auxDef_12150) (aux_sym_2231 : aux_sym_116) (aux_sym_6817 : auxDef_11391) (hs : AuxNs46 fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_3360 (aux_sym_7835 β.1)) +
      (g : ℤ) * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_5474 (aux_sym_7835 β.1)) +
      (0 : ℤ) * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_3360 (aux_sym_7835 β.1)) +
      (2 * g + 1 : ℤ) * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_5474 (aux_sym_7835 β.1)) +
      (1 - g : ℤ) * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1)) := by
  have hg : 2 ≤ aux_sym_2928 Ω F := h.aux_sym_2928 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have aux_sym_2765 := k.fld_761.mean L Ω t hB
  have neg (ψ : aux_sym_3292 L t → ℝ) (hψ : AuxNs46 ψ) : aux_sym_181 (fun β => -ψ β) = -aux_sym_181 ψ :=
    show aux_sym_181 (-ψ) = _ by simpa using aux_sym_2765.fld_1035.smul (-1) ψ hψ
  obtain ⟨n1, aux_sym_6544, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, aux_sym_1112⟩ := k.fld_1364 L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := aux_sym_2231 L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.aux_sym_3124.mono (by omega))
    (hC ▸ h.aux_sym_7090) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_2231 L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.aux_sym_3124.mono (by omega))
    (hC ▸ h.aux_sym_7090) (hC ▸ h.aux_sym_1413) (k.aux_sym_6983 L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_3360 (aux_sym_7835 β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, aux_sym_6544, hC] at this
    exact this
  have e2 : aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_5474 (aux_sym_7835 β.1)) = C.la + C.aux_sym_5702 := by
    have := neg _ aux_sym_3055
    rw [aux_sym_2416, neg_neg, Nat.cast_ofNat, aux_sym_1112 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have aux_sym_7858 : aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1)) ≤ C.aux_decl_190 := by
    have s1 : AuxNs46 fun β : aux_sym_3292 L t => -D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1) := aux_sym_2765.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := aux_sym_2765.fld_1035.nonneg _ (aux_sym_2765.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := aux_lem_5392 k h_step_53197 aux_sym_7413 sp re aux_sym_6979 aux_sym_9982 hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := aux_sym_2765.fld_1035.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := aux_sym_6817 L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.aux_decl_190 = 12 * C.la - C.aux_sym_5702 := by rw [AuxNs409.aux_sym_5702]; ring
  simp only [h.aux_sym_2928] at x
  rw [hk] at aux_sym_7858
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem aux_le_lem_7716 (cl : AuxNs2638) (re : AuxNs315) (aux_sym_6979 : AuxNs395) (aux_sym_8154 : AuxNs5479) (aux_sym_10943 : auxDef_2654) (sp : AuxNs96.AuxNs263) (aux_sym_8840 : AuxNs1902)
    {K : Type} [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] {D : AuxNs6173 aux_sym_7787 K g s M} (h : D.aux_sym_7050 N)
    (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) {y : ℝ} (hy : AuxNs397 g v D.X D.b N y) : y ≤ D.aux_sym_10417.aux_sym_204 v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : AuxNs146 D.X w f) (x : AuxNs3202 r M) : ∃ c,
      aux_decl_215 v (aux_sym_5600 D.Q f) (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ w) x = v c ∧ ∑ i, (c • aux_decl_76 (aux_sym_5600 D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        aux_sym_3661.aux_sym_3628 v D.X D.b N w (∑ i, (c • aux_decl_76 (aux_sym_5600 D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := aux_lem_15232 v (aux_sym_5600 D.Q f) (h.aux_ne_zero_lem_974 v aux_sym_6979 h0 h1) x
    refine ⟨c, c1, aux_mem_lem_47 hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.aux_sym_7090 ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.sum_lem_33 cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' aux_sym_10146 aux_sym_10046 using pt (by omega) (by omega) h.q
  have h1 : D.aux_sym_10417.aux_sym_7269 v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, aux_sym_10046 (a i).2.2⟩
    have h3 : (aux_sym_5600 D.Q fun i => D.aux_decl_357 (c (a i).1 • aux_decl_76 D.aux_sym_10417.B (a i).1) (c (a i).2.1 • aux_decl_76 D.aux_sym_10417.B (a i).2.1)
        (c' (a i).2.2 • aux_decl_76 D.aux_sym_10417.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.aux_sym_10417.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, aux_sym_5600, Matrix.of_apply, AuxNs6173.aux_eq_lem_15795]
      exact ((h.aux_lem_3227 cl re (a i) j).smul cl _).2
    have h4 := aux_sym_10943 aux_sym_7787 K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.aux_sym_3124 h.aux_sym_7090 (fun i => h.aux_mem_lem_1230 re
      (c (a i).1 • aux_decl_76 D.aux_sym_10417.B (a i).1) (c (a i).2.1 • aux_decl_76 D.aux_sym_10417.B (a i).2.1) (c' (a i).2.2 • aux_decl_76 D.aux_sym_10417.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((aux_sym_8154 aux_sym_7787 _ _ _).2 v _ fun j => (h.aux_sym_1698 v aux_sym_6979 (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← aux_sym_10146]
    rfl
  have h5 := Real.log_le_log (h.aux_lt_lem_92 v cl re aux_sym_6979 aux_sym_8154 sp aux_sym_8840 aux_sym_6589) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77
