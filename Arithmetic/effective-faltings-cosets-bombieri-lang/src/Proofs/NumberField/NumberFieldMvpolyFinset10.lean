module
public import Proofs.NumberField.NumberFieldDerivationMatrix
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyFinset6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs6351
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790
open MvPolynomial

def auxDef_4941 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : AuxNs1828 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (1 : K) := by
  classical
  have aux_sym_8036 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right aux_sym_8036.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair aux_sym_8036, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem aux_lem_4687 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_lem_3156 h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem aux_decl_373 {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : AuxNs32.AuxNs263 G) (hP : auxDef_4018 g P T) (hD : aux_sym_8946.auxDef_5423 P T) (hs : s ≤ g)
    (ht : ∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) (hb : aux_sym_9536 g (P.x ∘ T) b) :
    (auxDef_4941 P T hP.2.1).AuxStruct302 (G^[3] g) t ∧
      (auxDef_4941 P T hP.2.1).AuxStruct302 (G^[3] g) (fun I : Fin P.n → Fin s => b * aux_sym_211 P.aux_sym_1508 (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ aux_sym_9536 (G' g) (P.x ∘ T) b ∧
      (∀ j, aux_sym_9536 (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, aux_sym_9536 (G' g) (P.x ∘ T) (shift t I S i)) ∧
        aux_sym_9536 (G' g) (P.x ∘ T) (aux_sym_211 P.aux_sym_1508 (t ∘ I)) ∧
        aux_sym_9536 (G' g) (P.x ∘ T) (P.aux_sym_10671 (shift t I S)) := by
  classical
  have h_step_52168 := hG.1
  have hn : P.n ≤ g := AuxNs745.aux_le_lem_3229 hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have aux_sym_10764 : ∀ i, g ≤ G^[i] g := fun i => h_step_52168.aux_sym_582 i g
  set E := auxDef_4941 P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have aux_sym_9871 : ∀ l, E.AuxStruct302 g fun i => P.aux_sym_1508 l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change aux_sym_9536 g (P.x ∘ T) (P.aux_sym_1508 l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact aux_lem_12297 _ hg
    · exact aux_lem_19447 _ hg
  have h_step_4656 : ∀ I : Fin P.n → Fin s, aux_sym_9536 (G^[2] g) (P.x ∘ T) (aux_sym_211 P.aux_sym_1508 (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (aux_sym_10764 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.aux_sym_1508 l) (t (I i)) (aux_sym_9871 l) (ht (I i))
  have h_step_48611 : ∀ I : Fin P.n → Fin s, aux_sym_9536 (G^[3] g) (P.x ∘ T) (b * aux_sym_211 P.aux_sym_1508 (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (aux_lem_3156 (aux_sym_10764 2) hb) (h_step_4656 I)).2.1
  have hshift : ∀ I S i, aux_sym_9536 (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (aux_lem_12297 _ hg) (ht (I i))).1
    · exact aux_lem_3156 (aux_sym_10764 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (aux_sym_10764 3), by rw [Fintype.card_fin]; exact hs.trans (aux_sym_10764 3),
    fun j => aux_lem_3156 (aux_sym_10764 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (aux_sym_10764 3), ?_, h_step_48611⟩, ?_,
    aux_lem_3156 (hlift (aux_sym_10764 0) (by norm_num)) hb, fun j => aux_lem_3156 (hlift (aux_sym_10764 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => aux_lem_3156 (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact h_step_52168.up (h_step_52168.aux_sym_32 (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      h_step_52168.aux_sym_351 (i := 1) (by have := h_step_52168.aux_sym_117 g; simp only [Function.iterate_one]; omega) (aux_sym_10764 1)
    exact hlift (h_step_52168.aux_sym_266 h4 (h_step_52168.up h2 (by norm_num))) (by norm_num)
  · exact aux_lem_3156 (hlift le_rfl (by norm_num)) (h_step_4656 I)
  · have h := (AuxNs745.aux_lem_18224 h_step_52168 hS (aux_lem_4687 (aux_sym_10764 1) hP) hD
      (aux_lem_3156 (aux_sym_10764 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact aux_lem_3156 (hlift le_rfl (by norm_num)) h

end aux_sym_5167.AuxNs416.AuxNs6351
