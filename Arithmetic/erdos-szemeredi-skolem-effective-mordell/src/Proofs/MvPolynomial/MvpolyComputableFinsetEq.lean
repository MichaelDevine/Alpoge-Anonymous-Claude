module
public import Proofs.MvPolynomial.MvpolyIdealPrime
import Proofs.MvPolynomial.MvpolyComputableFinset3
import Proofs.MvPolynomial.MvpolyMatrixIdealLe

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MvpolyComputableNs2

open Encodable in
private theorem eq_of_list_lem_133 (hcomplete : listDef_34) (x : ℕ × List AuxNs2550) :
    ∃ k : ℕ, listDef_71 x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def listDef_89 (hcomplete : listDef_34) (x : ℕ × List AuxNs2550) : listDef_37 :=
  (decode (Nat.find (eq_of_list_lem_133 hcomplete x))).getD default

private theorem eq_of_list_lem_10 (hcomplete : listDef_34) (x : ℕ × List AuxNs2550) :
    listDef_71 x.1 x.2 (listDef_89 hcomplete x) = true :=
  Nat.find_spec (eq_of_list_lem_133 hcomplete x)

open Encodable in
private theorem computable_lem_293 (hcomplete : listDef_34) (hcomp : computableListDef_12) :
    Computable (listDef_89 hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List AuxNs2550) × ℕ =>
      listDef_71 p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (eq_of_list_lem_133 hcomplete))) (Computable.const default)

private def auxDef_719 (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem aux_le_lem_1388 (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ auxDef_719 f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (auxDef_719 f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (aux_le_lem_1388 f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem computable_lem_430 {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => auxDef_719 (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def listDef_66 (s i : ℕ) : ℕ × List AuxNs2550 := (listDef_58 s).getD i default

private theorem computable_lem_712 : Computable₂ listDef_66 :=
  ((Primrec.list_getD default).comp (computable_lem_677.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def auxDef_7458 (hcomplete : listDef_34) (s : ℕ) : ℕ :=
  auxDef_719 (fun i => (listDef_89 hcomplete (listDef_66 s i)).1.length) (listDef_58 s).length

private def auxDef_12906 (hcomplete : listDef_34) (s : ℕ) : ℕ :=
  auxDef_719 (fun i => auxDef_9285 (listDef_66 s i).1 (listDef_89 hcomplete (listDef_66 s i)))
    (listDef_58 s).length + s + 1

private theorem computable_lem_846 (hcomplete : listDef_34)
    (hcomp : computableListDef_12) :
    Computable (auxDef_7458 hcomplete) := by
  have hf : Computable₂ fun s i => (listDef_89 hcomplete (listDef_66 s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((computable_lem_293 hcomplete hcomp).comp
      computable_lem_712))).to₂
  have hN : Computable fun s => (listDef_58 s).length :=
    Computable.list_length.comp computable_lem_677.to_comp
  exact computable_lem_430 hf hN

private theorem computable_lem_744 (hcomplete : listDef_34)
    (hcomp : computableListDef_12) :
    Computable (auxDef_12906 hcomplete) := by
  have hf : Computable₂ fun s i =>
      auxDef_9285 (listDef_66 s i).1 (listDef_89 hcomplete (listDef_66 s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp computable_lem_712)
      ((computable_lem_293 hcomplete hcomp).comp computable_lem_712))).to₂
  have hN : Computable fun s => (listDef_58 s).length :=
    Computable.list_length.comp computable_lem_677.to_comp
  have hmax := computable_lem_430 hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem aux_lem_29778 {α : Type} [Fintype α] [DecidableEq α] {V : AuxNs426 α}
    {s t : ℕ} (h : V.AuxNs597 s) (hst : s ≤ t) : V.AuxNs597 t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def mvpolyListDef {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (h_step_54949 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List AuxNs2550 :=
  List.ofFn fun j => mvpolyCoeffListDef (rename eι (ρ (h_step_54949.symm j)))

private theorem of_mvpoly_lem_143 {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (h_step_54949 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (mvpolyListDef eι h_step_54949 ρ).length) :
    ((mvpolyListDef eι h_step_54949 ρ).get j).aux_sym_131 n =
      rename eι (ρ (h_step_54949.symm (Fin.cast (by simp [mvpolyListDef]) j))) := by
  have := List.get_ofFn (fun j => mvpolyCoeffListDef (rename eι (ρ (h_step_54949.symm j)))) j
  rw [show (mvpolyListDef eι h_step_54949 ρ).get j = _ from this, eq_of_mvpoly_lem_157]
  rfl

private theorem card_mem_of_mvpoly_lem {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (h_step_54949 : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : mvpolyCardCoeffDef_2 ρ s) : (Fintype.card ι, mvpolyListDef eι h_step_54949 ρ) ∈ listDef_58 s := by
  obtain ⟨hι, hκ, aux_sym_8921⟩ := hρ
  refine mem_of_list_lem_65 hι (by simpa [mvpolyListDef] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine mem_of_mvpoly_coeff_lem_3 _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (aux_sym_8921 _).1)
  · exact coeff_le_of_mvpoly_lem_35 eι.injective (aux_sym_8921 _).2 d

private def auxDef_1424 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem aux_eq_lem_3802 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : auxDef_1424 d f m t = f ⟨t, h⟩ := by
  simp [auxDef_1424, h]

private theorem aux_eq_lem_10681 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : auxDef_1424 d f m t = d := by
  simp [auxDef_1424, h]

private theorem aux_eq_lem_2080 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (h_step_9496 : L ≤ m)
    (t : Fin L) : auxDef_1424 d f m (Fin.castLE h_step_9496 t) = f t := by
  simp [auxDef_1424]

public theorem aux_lem_23566 :
    auxDef_9526 := by
  intro h_step_27060 hcomplete hcomp
  refine ⟨auxDef_7458 hcomplete, auxDef_12906 hcomplete, computable_lem_846 hcomplete hcomp,
    computable_lem_744 hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let h_step_54949 : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, mvpolyListDef eι h_step_54949 ρ) ∈ listDef_58 s := card_mem_of_mvpoly_lem eι h_step_54949 ρ hρ
  obtain ⟨i, hi, h_step_29053⟩ :
      ∃ i < (listDef_58 s).length, listDef_66 s i = (n, mvpolyListDef eι h_step_54949 ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [listDef_66, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := listDef_89 hcomplete (n, mvpolyListDef eι h_step_54949 ρ) with hc
  have h_step_28877 : listDef_71 n (mvpolyListDef eι h_step_54949 ρ) c = true :=
    eq_of_list_lem_10 hcomplete (n, mvpolyListDef eι h_step_54949 ρ)
  have hlen : c.1.length ≤ auxDef_7458 hcomplete s := by
    have := aux_le_lem_1388 (fun i => (listDef_89 hcomplete (listDef_66 s i)).1.length) hi
    simpa [auxDef_7458, h_step_29053] using this
  have hsize : auxDef_9285 n c ≤ auxDef_12906 hcomplete s := by
    have := aux_le_lem_1388
      (fun i => auxDef_9285 (listDef_66 s i).1 (listDef_89 hcomplete (listDef_66 s i))) hi
    simp only [h_step_29053] at this
    rw [← hc] at this
    unfold auxDef_12906
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ auxDef_12906 hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold auxDef_12906
    omega
  obtain ⟨V, lam, hV, h_step_30888, hcover⟩ := h_step_27060 n (mvpolyListDef eι h_step_54949 ρ) c h_step_28877
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have h_step_34339 : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have h_step_2189 : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have h_step_22909 : ((auxDef_9285 n c : ℕ) : ℤ) ≤ auxDef_12906 hcomplete s := by exact_mod_cast hsize
  refine ⟨auxDef_1424 (AuxNs426.optionDef_56 ι) (fun t => (V t).mvpolyMatrixAlgHomDef_4 E) _,
    auxDef_1424 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [aux_eq_lem_3802 _ _ _ h, aux_eq_lem_3802 _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).aux_lem_12746 E h1,
        aux_lem_29778 ((V _).aux_lem_28874 E h2) hsize, fun l => (h3 _).trans h_step_22909⟩
    · rw [aux_eq_lem_10681 _ _ _ h, aux_eq_lem_10681 _ _ _ h]
      refine ⟨AuxNs426.aux_lem_26102 ι,
        AuxNs426.of_card_lem_68 ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [aux_eq_lem_3802 _ _ _ h]
      have hj := h_step_30888 ⟨t, h⟩ (Fin.cast (by simp [mvpolyListDef]) (h_step_54949 j))
      have h_step_55918 := (V ⟨t, h⟩).ideal_mem_of_mvpoly_lem_8 E hj
      have aux_sym_8159 : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((mvpolyListDef eι h_step_54949 ρ).get (Fin.cast (by simp [mvpolyListDef]) (h_step_54949 j))).aux_sym_131 n)) =
          ((V ⟨t, h⟩).mvpolyMatrixAlgHomDef_4 E).Δ * rename some (ρ j) := by
        rw [of_mvpoly_lem_143, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have h_step_55675 : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [h_step_34339, eι]
        rw [h_step_55675]
      rwa [aux_sym_8159] at h_step_55918
    · rw [aux_eq_lem_10681 _ _ _ h]
      simp [AuxNs426.optionDef_56]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (mvpolyListDef eι h_step_54949 ρ).length,
        aeval (x ∘ eι.symm) (((mvpolyListDef eι h_step_54949 ρ).get j).aux_sym_131 n) = 0 := by
      intro j
      rw [of_mvpoly_lem_143, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have aux_sym_2202 : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, h_step_2189, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [h_step_34339]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [aux_eq_lem_2080 _ _ hlen, aux_eq_lem_2080 _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).aux_lem_28940 E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, aux_sym_2202]
      exact h1 _
    · rw [aux_eq_lem_2080 _ _ hlen, aux_eq_lem_2080 _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, aux_sym_2202]
      exact h2

end aux_sym_5167.aux_sym_6953
