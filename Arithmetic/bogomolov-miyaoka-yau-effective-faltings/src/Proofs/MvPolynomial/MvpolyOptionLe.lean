import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_9459 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (k b : ℕ) : b + k ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[k] b + 2 ≤ (G^[k] b + 2) ^ (G^[k] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[k] b)
    omega

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact le_trans (Nat.le_add_right _ _) (aux_le_lem_9459 hG c _)

private theorem aux_lem_15225 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, (aux_lem_31905 σ σ e e' H H).1 h hb, hz⟩

private theorem aux_lem_688 (e : ℕ) {F : Type} [Field F] [CharZero F] (t : Fin 0 → F) :
    ¬ aux_sym_6190 e t := by
  rintro ⟨H, hH, -, hz⟩
  rw [H.eq_C_of_isEmpty, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [H.eq_C_of_isEmpty, hz, C_0])

private theorem aux_le_lem_7326 {r : ℕ → ℕ} {N : ℕ} (hr : ∀ i, r (i + 1) ≤ r i) (h0 : r 0 ≤ N) :
    ∃ i ≤ N, r (i + 1) = r i := by
  by_contra hc
  push Not at hc
  have key : ∀ i ≤ N + 1, r i + i ≤ r 0 := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      intro hk
      have := hc k (by omega)
      have := hr k
      have := ih (by omega)
      omega
  have := key (N + 1) le_rfl
  omega

private theorem aux_le_lem_9103 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (g : ℕ) : 100 * (g + 100) ≤ G^[99] g := by
  have hx : g + 98 ≤ G^[98] g := aux_le_lem_9459 hG 98 g
  rw [Function.iterate_succ_apply']
  set x := G^[98] g
  have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (x + 2) ^ (x + 2) ≤ G x := hG.2 x
  nlinarith

private theorem aux_lem_28934 {s n N : ℕ} (hs : 2 ≤ s) {F : Type} [Field F] (y : Fin N → F) (T : Fin n → Fin N)
    (p : Fin N) (j : Fin n) (hj : T j = p) : aux_sym_9536 s (y ∘ T) (y p) := by
  refine ⟨X none - X (some j), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    exact Option.some_ne_none j (X_injective h).symm
  · have hA := aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 s (X none) (-X (some j))
    have hB := aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 s (X (some j)) 0
    have h2 : aux_sym_388 (1 + 1) (X none + -X (some j) : MvPolynomial (Option (Fin n)) ℤ) :=
      hA.2.2.2.2.2.1 (hA.2.2.1 none) (hB.2.2.2.2.1 (hB.2.2.1 (some j)))
    rw [← sub_eq_add_neg] at h2
    exact (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 2 s _ 0).1 hs h2
  · simp [hj]

private theorem aux_lem_13969 {s n N : ℕ} {F : Type} [Field F] (y : Fin N → F)
    (T : Fin n → Fin N) (p : Fin N) (h : aux_sym_6190 s (y ∘ Fin.cons p T)) : aux_sym_9536 s (y ∘ T) (y p) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Fin.cons none some : Fin (n + 1) → Option (Fin n)) :=
    Fin.cons_injective_iff.2 ⟨by simp, Option.some_injective _⟩
  refine ⟨rename (Fin.cons none some) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero]))
  · exact (aux_lem_31905 (Fin (n + 1)) (Option (Fin n)) s s H H).2.2.2.2.2.2.2.2.2.1 hb (Fin.cons none some)
  · have hcomp : (fun o : Option (Fin n) => o.elim (y p) (y ∘ T)) ∘ Fin.cons none some = y ∘ Fin.cons p T := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [aeval_rename, hcomp]
    exact hz

theorem aux_lem_33524 : auxDef_1409 := by
  classical
  intro G hG g N F _ _ y hN
  let e : ℕ → ℕ := fun i => G^[99 * i + 1] g
  let Free : ℕ → ℕ → Prop := fun l n => ∃ T : Fin n → Fin N, Function.Injective T ∧ ¬ aux_sym_6190 l (y ∘ T)
  let r : ℕ → ℕ := fun i => Nat.findGreatest (Free (e i)) N
  have h_step_1219 : ∀ l, Free l 0 := fun l => ⟨Fin.elim0, fun a => a.elim0, aux_lem_688 l _⟩
  have he : ∀ i, G^[99] (e i) = e (i + 1) := by
    intro i
    simp only [e, ← Function.iterate_add_apply]
    congr 1
    ring
  have hmono : ∀ i, r (i + 1) ≤ r i := by
    intro i
    refine Nat.findGreatest_mono_left (fun n ⟨T, hT, hx⟩ => ⟨T, hT, fun hex => hx ?_⟩) N
    exact aux_lem_15225 (by rw [← he]; exact le_trans (Nat.le_add_right _ _) (aux_le_lem_9459 hG 99 _)) hex
  obtain ⟨i, aux_sym_11024, hi⟩ := aux_le_lem_7326 hmono (Nat.findGreatest_le N)
  obtain ⟨T, hT, hx⟩ := Nat.findGreatest_spec (P := Free (e (i + 1))) (Nat.zero_le N) (h_step_1219 _)
  have aux_sym_4074 : 2 ≤ e i := by
    have h1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 g
    have h3 := aux_le_lem_5421 hG (i := 1) (j := 99 * i + 1) (by omega) g
    simp only [Function.iterate_one] at h3
    simp only [e]
    omega
  refine ⟨e i, r (i + 1), T, le_trans (Nat.le_add_right _ _) (aux_le_lem_9459 hG _ _), Nat.findGreatest_le N, ?_, by rw [he]; exact hx, fun p => ?_⟩
  · rw [he]
    refine aux_le_lem_5421 hG ?_ g
    have := aux_le_lem_9103 hG g
    omega
  · by_cases hp : p ∈ Set.range T
    · obtain ⟨j, hj⟩ := hp
      exact aux_lem_28934 aux_sym_4074 y T p j hj
    · have hinj : Function.Injective (Fin.cons p T : Fin (r (i + 1) + 1) → Fin N) :=
        Fin.cons_injective_iff.2 ⟨hp, hT⟩
      have hle : r (i + 1) + 1 ≤ N := Fin.le_of_injective _ hinj
      have hlt : r i < r (i + 1) + 1 := by omega
      have hnot : ¬ Free (e i) (r (i + 1) + 1) := Nat.findGreatest_is_greatest hlt hle
      refine aux_lem_13969 y T p ?_
      by_contra hex
      exact hnot ⟨Fin.cons p T, hinj, hex⟩

end aux_sym_5167.aux_sym_7962.Cone
