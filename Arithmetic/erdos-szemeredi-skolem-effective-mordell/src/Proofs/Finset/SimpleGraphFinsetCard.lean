module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

variable {ι : Type*}

private def simpleGraphFinsetDef (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def finsetDef_183 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (simpleGraphFinsetDef p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def finsetDef_106 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬finsetDef_183 p 𝓑 i

private def finsetDef_358 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (simpleGraphFinsetDef p 𝓑).Reachable i j})

open Classical in
private def finsetDef_374 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if finsetDef_106 p 𝓑 i then P * ((finsetDef_358 p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem aux_ne_lem_23 {i j : ι} (h : (simpleGraphFinsetDef p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨aux_sym_8036, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, aux_sym_8036, I, hI, hi, hj⟩
  · exact ⟨hp.symm, aux_sym_8036, I, hI, hi, hj⟩

private theorem aux_eq_lem_13207 {i j : ι} (h : (simpleGraphFinsetDef p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (aux_ne_lem_23 hadj).1.trans ih

private theorem of_finset_lem_236 {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (simpleGraphFinsetDef p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem aux_le_lem_6307 {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (simpleGraphFinsetDef p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, aux_sym_8036, I, hI, ha, hb⟩ := aux_ne_lem_23 hadj
    have h1 := (hB I hI _ ha _ hb aux_sym_8036 hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem card_le_lem_248 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (simpleGraphFinsetDef p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := aux_le_lem_6307 hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem card_lt_lem_25 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : finsetDef_183 p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (aux_eq_lem_13207 hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := card_le_lem_248 hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem aux_iff_lem_2069 {i j : ι} (h : (simpleGraphFinsetDef p 𝓑).Reachable i j) :
    finsetDef_358 p e 𝓑 i = finsetDef_358 p e 𝓑 j ∧ (finsetDef_183 p 𝓑 i ↔ finsetDef_183 p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (simpleGraphFinsetDef p 𝓑).Reachable i x} = {x | (simpleGraphFinsetDef p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [finsetDef_358, hs]

private theorem aux_eq_lem_3185 {m₀ P : ℕ} {i j : ι} (h : (simpleGraphFinsetDef p 𝓑).Reachable i j) :
    finsetDef_374 p e 𝓑 m₀ P i = finsetDef_374 p e 𝓑 m₀ P j := by
  obtain ⟨aux_sym_2099, h_step_42004⟩ := aux_iff_lem_2069 (e := e) h
  have hl : finsetDef_106 p 𝓑 i ↔ finsetDef_106 p 𝓑 j := by
    rw [finsetDef_106, finsetDef_106, aux_eq_lem_13207 h, h_step_42004]
  by_cases hi : finsetDef_106 p 𝓑 i
  · simp only [finsetDef_374, hi, hl.1 hi, ↓reduceIte, aux_sym_2099]
  · simp only [finsetDef_374, hi, mt hl.2 hi, ↓reduceIte]

private theorem aux_le_lem_9406 (i : ι) :
    (∃ j, (simpleGraphFinsetDef p 𝓑).Reachable i j ∧ e j = finsetDef_358 p e 𝓑 i) ∧
      ∀ j, (simpleGraphFinsetDef p 𝓑).Reachable i j → finsetDef_358 p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, h_step_48618⟩ := Nat.sInf_mem (s := e '' {j | (simpleGraphFinsetDef p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, h_step_48618⟩

private theorem aux_eq_zero_lem_121 {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ finsetDef_374 p e 𝓑 m₀ P i ∧ finsetDef_374 p e 𝓑 m₀ P i ≤ finsetDef_358 p e 𝓑 i - m₀ ∧
      (finsetDef_106 p 𝓑 i → finsetDef_358 p e 𝓑 i - m₀ < finsetDef_374 p e 𝓑 m₀ P i + P) ∧
      (¬finsetDef_106 p 𝓑 i → finsetDef_374 p e 𝓑 m₀ P i = 0) := by
  by_cases hi : finsetDef_106 p 𝓑 i
  · have aux_sym_6589 : finsetDef_374 p e 𝓑 m₀ P i = P * ((finsetDef_358 p e 𝓑 i - m₀) / P) := by
      simp only [finsetDef_374, hi, ↓reduceIte]
    rw [aux_sym_6589]
    have h1 := Nat.div_add_mod (finsetDef_358 p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (finsetDef_358 p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have aux_sym_6589 : finsetDef_374 p e 𝓑 m₀ P i = 0 := by simp only [finsetDef_374, hi, ↓reduceIte]
    rw [aux_sym_6589]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem eq_of_finset_lem_282 {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : finsetDef_106 p 𝓑 i) : p j = p i ∧ (simpleGraphFinsetDef p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, of_finset_lem_236 hI hi hj hpj.symm⟩

public theorem aux_lem_19105 : finsetCardDef_37 := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, finsetDef_374 p e 𝓑 m₀ P i ≤ e i := fun i =>
    (aux_eq_zero_lem_121 (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((aux_le_lem_9406 i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - finsetDef_374 p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (aux_eq_zero_lem_121 hP i).1
  · obtain ⟨-, h2, -, h4⟩ := aux_eq_zero_lem_121 (e := e) (m₀ := m₀) hP i
    have hl : finsetDef_106 p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have aux_sym_2099 := (aux_le_lem_9406 (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : finsetDef_183 p 𝓑 i
    · have h1 := card_lt_lem_25 hB hp ha
      have h2 := (aux_eq_zero_lem_121 (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : finsetDef_106 p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := aux_eq_zero_lem_121 (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, h_step_48618⟩ := (aux_le_lem_9406 (e := e) i).1
      have h4 := card_le_lem_248 hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases aux_sym_8976 : ∃ i ∈ I, finsetDef_106 p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := aux_sym_8976
      refine ⟨finsetDef_374 p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [aux_eq_lem_3185 (eq_of_finset_lem_282 hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(eq_of_finset_lem_282 hI hi₀ hj hl₀).1, (eq_of_finset_lem_282 hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(aux_eq_zero_lem_121 (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => aux_sym_8976 ⟨i, hi, hl⟩]
      simp

end aux_sym_5167.AuxNs191.AuxNs380
