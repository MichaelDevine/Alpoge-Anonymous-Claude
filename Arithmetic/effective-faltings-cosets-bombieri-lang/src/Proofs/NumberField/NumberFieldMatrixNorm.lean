module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.NumberField.NumberFieldMvpolyFinset6
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5510
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs745

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_6589⟩

private theorem aux_lem_4687 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => aux_lem_3156 h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [AuxStruct13.val, ha]

private theorem aux_eq_lem_1755 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hc, aux_sym_6400 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem aux_eq_lem_14377 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem norm_eq_of_number_field_lem_2 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem le_of_number_field_lem_65 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (aux_decl_18 a) ≤ w.bound (aux_decl_18 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : aux_decl_18 c = aux_decl_18 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (aux_decl_18 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (aux_decl_18 a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem aux_lem_26695 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (hT : aux_sym_8946.auxDef_5423 P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : aux_sym_9536 g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, aux_sym_9536 (G g) (P.x ∘ T) (u l)) :
    aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 u) ∧
      aux_sym_9536 (G^[6] g) (P.x ∘ T) (c * P.aux_sym_10671 u ^ e) := by
  classical
  let E : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.aux_sym_582 1 g
  have hx0 : aux_sym_9536 g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have aux_sym_5952 : aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 u) :=
    (aux_lem_18224 hG hL (aux_lem_4687 hg1 hP) hT (aux_lem_3156 hg1 hx0) hu).1
  refine ⟨aux_sym_5952, ?_⟩
  have h0 : aux_sym_9536 (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (aux_lem_3156 (hG.aux_sym_582 3 g) hx0)
      (aux_lem_3156 (hG.aux_sym_582 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have aux_sym_5406 : aux_sym_9536 (G^[5] g) (P.x ∘ T) (P.aux_sym_10671 u ^ e) := by
    have aux_sym_6395 := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.aux_sym_10671 u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.aux_sym_582 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact aux_sym_5952
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at aux_sym_6395
    rw [Function.iterate_succ_apply']
    exact aux_sym_6395
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (aux_lem_3156 (hG.aux_sym_582 5 g) hc) aux_sym_5406).2.1

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5510

namespace aux_sym_5167.AuxNs416.AuxNs4368
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs745 AuxNs5510

theorem aux_lem_5709 : AuxNs5510 := by
  classical
  intro hPL G G' h_step_51950 hL hC h_step_44540 hDF g P T s n e t b hP hT hs hn he ht hb aux_sym_989 aux_sym_2075 F _ _ z w hz hw
  have hG := h_step_51950.1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have h_step_38524 := aux_le_lem_3229 hP
  have hg1 : g ≤ G g := hG.aux_sym_582 1 g
  obtain ⟨h_step_24276, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using h_step_38524.trans hg1)
  let S : Set P.K := {f | aux_sym_9536 (G g) (P.x ∘ T) f}
  have : Fintype S := h_step_24276.fintype
  have h_step_31628 : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.aux_sym_10671 (fun l => (u l : P.K)) ≠ 0} × Fin n
  let aux_sym_425 : ι → P.K := fun j => b j.2 * P.aux_sym_10671 (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have h_step_34859 : g ≤ g₁ := hG.aux_sym_582 6 g
  have h_step_35149 : G g₁ ≤ G' g := h_step_51950.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 fun l => (u l : P.K)) ∧
      aux_sym_9536 g₁ (P.x ∘ T) (b i * P.aux_sym_10671 (fun l => (u l : P.K)) ^ e) :=
    fun u i => aux_lem_26695 hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.aux_sym_351 (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.aux_sym_582 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.aux_sym_32 (i := 2) h_step_31628 (h_step_38524.trans (hG.aux_sym_582 2 g))
  have h_step_14620 : E.AuxStruct302 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_step_38524.trans h_step_34859, by simpa using hs.trans h_step_34859,
      fun l => aux_lem_3156 h_step_34859 (ht l)⟩
  have hFc : E.AuxStruct302 g₁ aux_sym_425 :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_step_38524.trans h_step_34859, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have aux_sym_1515 : ∀ O : ValuationSubring E.K, AuxNs711 O t → ∃ j, 1 ≤ O.valuation (aux_sym_425 j) := by
    intro O hO
    obtain ⟨u, i, hu, h_step_35628, h1⟩ := hDF g P T s n e t b hP hT he ht hb aux_sym_989 aux_sym_2075 O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, h_step_35628⟩, i), h1⟩
  have hgen : auxDef_12161 (G g₁) E.y z := fun f hf => hz f (aux_lem_3156 h_step_35149 hf)
  obtain ⟨⟨⟨u, h_step_35628⟩, i⟩, hj⟩ := h_step_44540 E g₁ (Fin s) ι t aux_sym_425 h_step_14620 hFc aux_sym_1515 F z w hgen
    fun l => (hw l).trans (le_of_number_field_lem_65 hPL w h_step_34859)
  have hGG' : G g ≤ G' g := h_step_51950.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => aux_lem_3156 hGG' (u l).2, h_step_35628, ?_⟩
  have h_step_11398 : b i ∈ z.A := hz _ (aux_lem_3156 (hg1.trans hGG') (hb i))
  have h_step_46070 : P.aux_sym_10671 (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (aux_lem_3156 (h_step_51950.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (aux_decl_18 (G g₁)) * w.norm (z.val (b i * P.aux_sym_10671 (fun l => (u l : P.K)) ^ e)) at hj
  rw [aux_eq_lem_1755 z h_step_11398 (z.A.pow_mem h_step_46070 e), (hl _ _).1, aux_eq_lem_14377 z h_step_46070, norm_eq_of_number_field_lem_2 hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.aux_sym_10671 fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (le_of_number_field_lem_65 hPL w h_step_35149) hX)

end aux_sym_5167.AuxNs416.AuxNs4368
