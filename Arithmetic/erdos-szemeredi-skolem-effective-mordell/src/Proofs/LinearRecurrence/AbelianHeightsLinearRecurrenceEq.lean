module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810
import Proofs.PolynomialRings.AbelianHeightsPolynomialRings642
import Proofs.MatrixLinear.AbelianHeightsCoeffAbsLe

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PolynomialRingsNs908

open Encodable in
private theorem linear_recurrence_eq_lem_890 (hcomplete : IsPolynomialRingsExistsPred168) (x : ℕ × List PolynomialRingsNs810) :
    ∃ k : ℕ, polynomialRingsDef_890 x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def linearRecurrenceDef_224 (hcomplete : IsPolynomialRingsExistsPred168) (x : ℕ × List PolynomialRingsNs810) : polynomialRingsDef_492 :=
  (decode (Nat.find (linear_recurrence_eq_lem_890 hcomplete x))).getD default

private theorem linear_recurrence_eq_lem_44 (hcomplete : IsPolynomialRingsExistsPred168) (x : ℕ × List PolynomialRingsNs810) :
    polynomialRingsDef_890 x.1 x.2 (linearRecurrenceDef_224 hcomplete x) = true :=
  Nat.find_spec (linear_recurrence_eq_lem_890 hcomplete x)

open Encodable in
private theorem computable_prop_lem_68 (hcomplete : IsPolynomialRingsExistsPred168) (hcomp : IsComputableEqPred134) :
    Computable (linearRecurrenceDef_224 hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List PolynomialRingsNs810) × ℕ =>
      polynomialRingsDef_890 p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (linear_recurrence_eq_lem_890 hcomplete))) (Computable.const default)

private def linearRecurrenceDef_12 (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem computable_eq_of_abs_lem_2 (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ linearRecurrenceDef_12 f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (linearRecurrenceDef_12 f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (computable_eq_of_abs_lem_2 f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem computable_eq_lem_670 {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => linearRecurrenceDef_12 (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def computableDef_32 (s i : ℕ) : ℕ × List PolynomialRingsNs810 := (polynomialRingsDef_694 s).getD i default

private theorem computable_eq_lem_1090 : Computable₂ computableDef_32 :=
  ((Primrec.list_getD default).comp (mvpoly_poly_eq_lem_2036.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def linearRecurrenceDef_130 (hcomplete : IsPolynomialRingsExistsPred168) (s : ℕ) : ℕ :=
  linearRecurrenceDef_12 (fun i => (linearRecurrenceDef_224 hcomplete (computableDef_32 s i)).1.length) (polynomialRingsDef_694 s).length

private def wittSubspaceDef_956 (hcomplete : IsPolynomialRingsExistsPred168) (s : ℕ) : ℕ :=
  linearRecurrenceDef_12 (fun i => polynomialRingsDef_834 (computableDef_32 s i).1 (linearRecurrenceDef_224 hcomplete (computableDef_32 s i)))
    (polynomialRingsDef_694 s).length + s + 1

private theorem computable_prop_lem_158 (hcomplete : IsPolynomialRingsExistsPred168)
    (hcomp : IsComputableEqPred134) :
    Computable (linearRecurrenceDef_130 hcomplete) := by
  have hf : Computable₂ fun s i => (linearRecurrenceDef_224 hcomplete (computableDef_32 s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((computable_prop_lem_68 hcomplete hcomp).comp
      computable_eq_lem_1090))).to₂
  have hN : Computable fun s => (polynomialRingsDef_694 s).length :=
    Computable.list_length.comp mvpoly_poly_eq_lem_2036.to_comp
  exact computable_eq_lem_670 hf hN

private theorem computable_prop_lem_144 (hcomplete : IsPolynomialRingsExistsPred168)
    (hcomp : IsComputableEqPred134) :
    Computable (wittSubspaceDef_956 hcomplete) := by
  have hf : Computable₂ fun s i =>
      polynomialRingsDef_834 (computableDef_32 s i).1 (linearRecurrenceDef_224 hcomplete (computableDef_32 s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp computable_eq_lem_1090)
      ((computable_prop_lem_68 hcomplete hcomp).comp computable_eq_lem_1090))).to₂
  have hN : Computable fun s => (polynomialRingsDef_694 s).length :=
    Computable.list_length.comp mvpoly_poly_eq_lem_2036.to_comp
  have hmax := computable_eq_lem_670 hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem linear_recurrence_prop_lem_166 {α : Type} [Fintype α] [DecidableEq α] {V : WittSubspaceNs72 α}
    {s t : ℕ} (h : V.AbelianHeightsNs38 s) (hst : s ≤ t) : V.AbelianHeightsNs38 t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def mvpolyPolyDef_180 {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (h_step_hyp_62068 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List PolynomialRingsNs810 :=
  List.ofFn fun j => mvpolyPolySuppDef_12 (rename eι (ρ (h_step_hyp_62068.symm j)))

private theorem linear_recurrence_eq_of_mvpoly_poly_lem_6 {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (h_step_hyp_62068 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (mvpolyPolyDef_180 eι h_step_hyp_62068 ρ).length) :
    ((mvpolyPolyDef_180 eι h_step_hyp_62068 ρ).get j).mvpolyPolyProdDef n =
      rename eι (ρ (h_step_hyp_62068.symm (Fin.cast (by simp [mvpolyPolyDef_180]) j))) := by
  have := List.get_ofFn (fun j => mvpolyPolySuppDef_12 (rename eι (ρ (h_step_hyp_62068.symm j)))) j
  rw [show (mvpolyPolyDef_180 eι h_step_hyp_62068 ρ).get j = _ from this, polynomial_rings_eq_of_mvpoly_poly_lem_700]
  rfl

private theorem card_mem_of_mvpoly_poly_lem {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (h_step_hyp_62068 : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : IsMvpolyPolyPropPred88 ρ s) : (Fintype.card ι, mvpolyPolyDef_180 eι h_step_hyp_62068 ρ) ∈ polynomialRingsDef_694 s := by
  obtain ⟨hι, hκ, IsPolyCoeffNatDegLePred6⟩ := hρ
  refine polynomial_rings_mem_lem_602 hι (by simpa [mvpolyPolyDef_180] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine polynomial_rings_mem_of_mvpoly_poly_lem_224 _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (IsPolyCoeffNatDegLePred6 _).1)
  · exact coeff_abs_le_of_mvpoly_poly_lem_14 eι.injective (IsPolyCoeffNatDegLePred6 _).2 d

private def IsLinearRecurrenceLtPred2 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem linear_recurrence_eq_lem_234 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : IsLinearRecurrenceLtPred2 d f m t = f ⟨t, h⟩ := by
  simp [IsLinearRecurrenceLtPred2, h]

private theorem linear_recurrence_eq_lem_656 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : IsLinearRecurrenceLtPred2 d f m t = d := by
  simp [IsLinearRecurrenceLtPred2, h]

private theorem linear_recurrence_eq_lem_112 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (h_log_supp_eq_hyp : L ≤ m)
    (t : Fin L) : IsLinearRecurrenceLtPred2 d f m (Fin.castLE h_log_supp_eq_hyp t) = f t := by
  simp [IsLinearRecurrenceLtPred2]

public theorem linear_recurrence_prop_lem_126 :
    IsPolynomialRingsEqPred1124 := by
  intro h_step_hyp_30646 hcomplete hcomp
  refine ⟨linearRecurrenceDef_130 hcomplete, wittSubspaceDef_956 hcomplete, computable_prop_lem_158 hcomplete hcomp,
    computable_prop_lem_144 hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let h_step_hyp_62068 : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, mvpolyPolyDef_180 eι h_step_hyp_62068 ρ) ∈ polynomialRingsDef_694 s := card_mem_of_mvpoly_poly_lem eι h_step_hyp_62068 ρ hρ
  obtain ⟨i, hi, h_eq_hyp_5016⟩ :
      ∃ i < (polynomialRingsDef_694 s).length, computableDef_32 s i = (n, mvpolyPolyDef_180 eι h_step_hyp_62068 ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [computableDef_32, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := linearRecurrenceDef_224 hcomplete (n, mvpolyPolyDef_180 eι h_step_hyp_62068 ρ) with hc
  have h_step_hyp_32764 : polynomialRingsDef_890 n (mvpolyPolyDef_180 eι h_step_hyp_62068 ρ) c = true :=
    linear_recurrence_eq_lem_44 hcomplete (n, mvpolyPolyDef_180 eι h_step_hyp_62068 ρ)
  have hlen : c.1.length ≤ linearRecurrenceDef_130 hcomplete s := by
    have := computable_eq_of_abs_lem_2 (fun i => (linearRecurrenceDef_224 hcomplete (computableDef_32 s i)).1.length) hi
    simpa [linearRecurrenceDef_130, h_eq_hyp_5016] using this
  have hsize : polynomialRingsDef_834 n c ≤ wittSubspaceDef_956 hcomplete s := by
    have := computable_eq_of_abs_lem_2
      (fun i => polynomialRingsDef_834 (computableDef_32 s i).1 (linearRecurrenceDef_224 hcomplete (computableDef_32 s i))) hi
    simp only [h_eq_hyp_5016] at this
    rw [← hc] at this
    unfold wittSubspaceDef_956
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ wittSubspaceDef_956 hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold wittSubspaceDef_956
    omega
  obtain ⟨V, lam, hV, h_ideal_norm_ideal_le_hyp_10, hcover⟩ := h_step_hyp_30646 n (mvpolyPolyDef_180 eι h_step_hyp_62068 ρ) c h_step_hyp_32764
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have h_step_hyp_38872 : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have h_step_hyp_2542 : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have h_le_hyp_6374 : ((polynomialRingsDef_834 n c : ℕ) : ℤ) ≤ wittSubspaceDef_956 hcomplete s := by exact_mod_cast hsize
  refine ⟨IsLinearRecurrenceLtPred2 (WittSubspaceNs72.matrixLinearDef_548 ι) (fun t => (V t).matrixLinearDef_1262 E) _,
    IsLinearRecurrenceLtPred2 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [linear_recurrence_eq_lem_234 _ _ _ h, linear_recurrence_eq_lem_234 _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).matrix_linear_prop_lem_908 E h1,
        linear_recurrence_prop_lem_166 ((V _).matrix_linear_prop_lem_2214 E h2) hsize, fun l => (h3 _).trans h_le_hyp_6374⟩
    · rw [linear_recurrence_eq_lem_656 _ _ _ h, linear_recurrence_eq_lem_656 _ _ _ h]
      refine ⟨WittSubspaceNs72.matrix_linear_prop_lem_1980 ι,
        WittSubspaceNs72.matrix_linear_prop_of_card_lem_8 ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [linear_recurrence_eq_lem_234 _ _ _ h]
      have hj := h_ideal_norm_ideal_le_hyp_10 ⟨t, h⟩ (Fin.cast (by simp [mvpolyPolyDef_180]) (h_step_hyp_62068 j))
      have h_eq_hyp_9790 := (V ⟨t, h⟩).ideal_mem_of_mvpoly_poly_lem_54 E hj
      have matrix_linear_eq_of_mvpoly_poly_lem_444 : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((mvpolyPolyDef_180 eι h_step_hyp_62068 ρ).get (Fin.cast (by simp [mvpolyPolyDef_180]) (h_step_hyp_62068 j))).mvpolyPolyProdDef n)) =
          ((V ⟨t, h⟩).matrixLinearDef_1262 E).Δ * rename some (ρ j) := by
        rw [linear_recurrence_eq_of_mvpoly_poly_lem_6, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have h_eq_hyp_9734 : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [h_step_hyp_38872, eι]
        rw [h_eq_hyp_9734]
      rwa [matrix_linear_eq_of_mvpoly_poly_lem_444] at h_eq_hyp_9790
    · rw [linear_recurrence_eq_lem_656 _ _ _ h]
      simp [WittSubspaceNs72.matrixLinearDef_548]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (mvpolyPolyDef_180 eι h_step_hyp_62068 ρ).length,
        aeval (x ∘ eι.symm) (((mvpolyPolyDef_180 eι h_step_hyp_62068 ρ).get j).mvpolyPolyProdDef n) = 0 := by
      intro j
      rw [linear_recurrence_eq_of_mvpoly_poly_lem_6, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have matrix_linear_exists_lem_288 : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, h_step_hyp_2542, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [h_step_hyp_38872]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [linear_recurrence_eq_lem_112 _ _ hlen, linear_recurrence_eq_lem_112 _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).matrix_linear_eq_lem_12204 E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, matrix_linear_exists_lem_288]
      exact h1 _
    · rw [linear_recurrence_eq_lem_112 _ _ hlen, linear_recurrence_eq_lem_112 _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, matrix_linear_exists_lem_288]
      exact h2

end Arithmetic2.AbelianHeights
