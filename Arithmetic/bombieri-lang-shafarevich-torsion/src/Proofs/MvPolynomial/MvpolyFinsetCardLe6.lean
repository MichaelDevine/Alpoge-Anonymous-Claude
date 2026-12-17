module
public import Proofs.WittVector.WittMvpolyPoly35

public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

variable {ι : Type}

private theorem coeff_le_of_mvpoly_lem_38 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : aux_sym_388 g q)
    (m : ι →₀ ℕ) : (q.coeff m).natAbs ≤ 2 ^ g := by
  refine le_trans ?_ hq.2
  by_cases hm : m ∈ q.support
  · exact Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

private theorem le_of_mvpoly_lem_133 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : aux_sym_388 g q)
    {m : ι →₀ ℕ} (hm : m ∈ q.support) (i : ι) : m i ≤ g :=
  (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree q i).trans hq.1)

private def finsuppDef_13 {g : ℕ} [Finite ι] (e : ι → Fin (g + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e i

private def mvpolyDef_48 (g : ℕ) [Finite ι] (q : MvPolynomial ι ℤ) : (ι → Fin (g + 1)) → ℤ :=
  fun e => q.coeff (finsuppDef_13 e)

private theorem aux_lem_31215 (g : ℕ) [Finite ι] :
    Set.InjOn (mvpolyDef_48 g) {q : MvPolynomial ι ℤ | aux_sym_388 g q} := by
  intro q hq q' hq' h
  ext m
  by_cases hm : ∀ i, m i ≤ g
  · have key := congrFun h fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have aux_sym_4200 : finsuppDef_13 (fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (g + 1))) = m := by
      ext i
      rfl
    dsimp only [mvpolyDef_48] at key
    rwa [aux_sym_4200] at key
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [notMem_support_iff.mp fun h' => hi (le_of_mvpoly_lem_133 hq h' i),
      notMem_support_iff.mp fun h' => hi (le_of_mvpoly_lem_133 hq' h' i)]

private theorem finset_mem_of_mvpoly_lem_3 {g : ℕ} [Fintype ι] [DecidableEq ι] {q : MvPolynomial ι ℤ}
    (hq : aux_sym_388 g q) :
    mvpolyDef_48 g q ∈ Fintype.piFinset fun _ => Finset.Icc (-2 ^ g : ℤ) (2 ^ g) := by
  refine Fintype.mem_piFinset.mpr fun e => Finset.mem_Icc.mpr (abs_le.mp ?_)
  rw [← Int.natCast_natAbs]
  exact_mod_cast coeff_le_of_mvpoly_lem_38 hq _

private theorem finset_card_lem_6 (g : ℕ) [Fintype ι] [DecidableEq ι] :
    (Fintype.piFinset fun _ : ι → Fin (g + 1) => Finset.Icc (-2 ^ g : ℤ) (2 ^ g)).card =
      (2 ^ (g + 1) + 1) ^ ((g + 1) ^ card ι) := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Int.card_Icc]
  have : (2 ^ g + 1 - -2 ^ g : ℤ) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem aux_le_lem_100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {c g : ℕ} (hc : c ≤ g) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ c) ≤ G (G g) := by
  have h1 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ (g + 2) ^ (g + 1) := Nat.one_le_pow _ _ (by omega)
  have hbase : 2 ^ (g + 1) + 1 ≤ (g + 2) ^ (g + 2) := by
    rw [pow_succ (g + 2) (g + 1)]
    nlinarith
  have aux_sym_4200 : (g + 1) ^ c ≤ (g + 2) ^ (g + 2) :=
    calc (g + 1) ^ c ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hc
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hg := hG.2 g
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ c) ≤ (G g + 2) ^ ((g + 1) ^ c) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := hG.2 _

theorem aux_lem_20442 : auxDef_2676 := by
  intro G G' hGG' ι _ g hc
  classical
  have hmaps : Set.MapsTo (mvpolyDef_48 g) {q : MvPolynomial ι ℤ | aux_sym_388 g q}
      (↑(Fintype.piFinset fun _ : ι → Fin (g + 1) => Finset.Icc (-2 ^ g : ℤ) (2 ^ g)) :
        Set ((ι → Fin (g + 1)) → ℤ)) :=
    fun _ hq => Finset.mem_coe.mpr (finset_mem_of_mvpoly_lem_3 hq)
  have hfin := Set.Finite.of_injOn hmaps (aux_lem_31215 g) (Finset.finite_toSet _)
  refine ⟨hfin.toFinset, ?_, fun q hq => hfin.mem_toFinset.mpr hq⟩
  have aux_sym_8526 : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hGG'.1.2 b))
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  calc _ ≤ _ := Set.ncard_le_ncard_of_injOn _ hmaps (aux_lem_31215 g)
    _ = _ := by rw [Set.ncard_coe_finset, finset_card_lem_6]
    _ ≤ G (G g) := aux_le_lem_100 hGG'.1 hc
    _ ≤ G' g := (Function.id_le_iterate_of_id_le aux_sym_8526 97 (G (G g))).trans (hGG'.2 g)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
