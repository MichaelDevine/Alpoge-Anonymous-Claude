module
public import Proofs.WittVector.WittMvpolyPoly35

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 g q) (hg : g ≤ g') : AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

private theorem aux_lem_4066 {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : AuxNs4833 g w x) (hg : g ≤ g') : AuxNs4833 g' w x := by
  obtain ⟨ν, hν, aux_sym_8036, hx⟩ := h
  exact ⟨ν, of_mvpoly_poly_lem_7 hν hg, aux_sym_8036, hx⟩

private theorem aux_lem_20031 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : AuxNs385 ι} {g g' : ℕ}
    (h : 𝒟.AuxNs302 g) (hg : g ≤ g') : 𝒟.AuxNs302 g' :=
  ⟨h.card_le.trans hg, fun l => of_mvpoly_poly_lem_7 (h.bounded l) hg, h.pos,
    aux_sym_6714 h.fld_2385 hg, h.fld_1629, h.fld_1977⟩

private theorem aux_le_lem_4312 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {k l : ℕ} (aux_sym_8910 : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using aux_le_lem_4312 hG _) aux_sym_8910

private theorem exists_of_mvpoly_finset_lem (hE : finsetDef_8) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs228 G)
    (hC : mvpolyFinsetDef_5 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : mvpolyDef_104 g S) (hD : aux_sym_388 g D) (ht : mvpolyAevalDef_105 S t) (h_step_21322 : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, AuxNs4833 h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : AuxNs385 ι, 𝒟.AuxNs302 (G^[2 * n + 1] h) ∧ 𝒟.aux_sym_5497 t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => aux_sym_6714 (hS q hq) hgh)
    (aux_sym_6714 hD hgh) ht h_step_21322 hroots with ⟨𝒟, hs, h_step_7003⟩ | hex
  · exact ⟨𝒟, aux_lem_20031 hs (aux_le_lem_5421 hG (k := 1) (by omega) h), h_step_7003⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have aux_sym_1930 : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have h_step_52989 := aux_le_lem_4312 hG (G h)
  obtain ⟨𝒟, hs, h_step_7003⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((aux_le_lem_4312 hG h).trans h_step_52989))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact aux_lem_4066 hri h_step_52989
      · exact hT ι F (G h) T i t (t l) hi hri (aux_lem_4066
          (hroots l fun h_step_10141 => hl (Finset.mem_erase.2 ⟨hli, h_step_10141⟩)) (aux_le_lem_4312 hG h))
  refine ⟨𝒟, ?_, h_step_7003⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem aux_lem_25658 : auxDef_13138 := by
  intro hE G G' aux_sym_5952 hT hC ι F _ _ _ _ g S D t hι hS hD ht h_step_21322
  obtain ⟨𝒟, hs, h_step_7003⟩ := exists_of_mvpoly_finset_lem hE aux_sym_5952.1 hT hC hι hS hD ht h_step_21322 (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, aux_lem_20031 hs ?_, h_step_7003⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_835 : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := aux_sym_5952.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := aux_le_lem_5421 aux_sym_5952.1 (by omega) g
  exact (aux_le_lem_5421 aux_sym_5952.1 h_step_835 g).trans (aux_sym_5952.2 g)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
