module
public import Proofs.Matrix.MatrixRingHomAlgHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs4133
open AuxNs1670

variable {g : ℕ}

def aux_sym_4111 (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def aux_sym_205 (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : AuxNs345 g M := fun j => (n j : ZMod (M ^ 2))

theorem aux_eq_lem_7285 (l q q' : Fin g ⊕ Fin g → ℚ) : aux_sym_71 l (q + q') = aux_sym_71 l q + aux_sym_71 l q' := by
  unfold aux_sym_71
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem aux_eq_lem_14508 (l q : Fin g ⊕ Fin g → ℚ) : aux_sym_71 l (-q) = -aux_sym_71 l q := by
  unfold aux_sym_71
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def auxDef_7274 (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (AuxNs345 g M) where
  carrier := {a | ∃ n, aux_sym_205 M n = a ∧ aux_sym_4111 M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [aux_sym_205], by convert P.zero_mem using 1; funext j; simp [aux_sym_4111]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [aux_sym_205], by convert P.add_mem hn hn' using 1; funext j; simp [aux_sym_4111, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [aux_sym_205], by convert P.neg_mem hn using 1; funext j; simp [aux_sym_4111, neg_div]⟩

theorem aux_eq_lem_14470 {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : aux_sym_205 M n = aux_sym_205 M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, aux_sym_4111 M n = aux_sym_4111 M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have aux_sym_7333 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [aux_sym_4111, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem aux_iff_lem_1511 {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    aux_sym_205 M n ∈ auxDef_7274 M P ↔ aux_sym_4111 M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := aux_eq_lem_14470 hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem aux_sym_8965 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = aux_sym_4111 M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = aux_sym_5201 τ q) : AuxNs352 τ M Q (auxDef_7274 M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (aux_iff_lem_1511 hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨aux_sym_4111 M n, (aux_iff_lem_1511 hM hP).1 hn, rfl⟩

def matrixComplexDef_163 (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (aux_sym_5201 τ) (aux_lem_8407 τ)

public theorem aux_lem_4588 : auxDef_5637 := by
  intro h_step_13802 _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT h_step_25591 h_step_33016
  obtain ⟨-, -, -, -, hinj, -⟩ := h_step_13802 g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have aux_sym_7333 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let h_step_33521 : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (matrixComplexDef_163 τ)
  have hint : ∀ q ∈ h_step_33521, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := h_step_25591 _ hq
    refine ⟨k, hinj ?_⟩
    change aux_sym_5201 τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have h_step_2790 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ h_step_33521 := fun k => h_step_33016 _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ h_step_33521, ∃ k : ℤ, aux_sym_71 l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [aux_sym_71]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [aux_eq_lem_7285, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [aux_eq_lem_14508, hk]; push_cast; ring⟩ }
  have h_step_7811 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [aux_sym_71]⟩
  have h_step_31415 : ∀ q ∈ h_step_33521, ∃ n, q = aux_sym_4111 M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [aux_sym_4111]; field_simp⟩
  have h_step_5322 : ∀ q ∈ PD, ∃ n, q = aux_sym_4111 M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (h_step_2790 (Pi.single (Sum.inr i) 1))
        have e : aux_sym_71 (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [aux_sym_71, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (h_step_2790 (Pi.single (Sum.inl i) 1))
        have e : aux_sym_71 (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [aux_sym_71, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [aux_sym_4111]; rw [← hc j]; field_simp⟩
  refine ⟨auxDef_7274 M h_step_33521, auxDef_7274 M PD, ⟨?_, ?_⟩, aux_sym_8965 hM τ h_step_2790 h_step_31415 _ ?_,
    aux_sym_8965 hM τ h_step_7811 h_step_5322 _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (aux_sym_5201 τ (aux_sym_4111 M n))).1 (h_step_25591 _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [aux_sym_4111] at h3
      rw [div_left_inj' aux_sym_7333] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, aux_sym_205 M n = m := ⟨aux_sym_9537 m, zmod_eq_lem_258 m⟩
    rw [aux_iff_lem_1511 hM h_step_7811]
    constructor
    · rintro hD a ⟨aux_sym_2268, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have h_step_46708 : aux_sym_2268 = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [aux_sym_4111] at h3
        rw [div_eq_iff aux_sym_7333] at h3
        have h4 : (aux_sym_2268 j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst h_step_46708
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : aux_sym_205 M (fun j => (M : ℤ) * l j) ∈ auxDef_7274 M h_step_33521 :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [aux_sym_4111]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, h_step_50983⟩ => h_step_50983 ▸ hq⟩
    obtain ⟨k, hk⟩ := h_step_25591 z hz
    exact ⟨_, show aux_sym_5201 τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end AuxNs4133
end aux_sym_5167.aux_sym_6953.Dual
