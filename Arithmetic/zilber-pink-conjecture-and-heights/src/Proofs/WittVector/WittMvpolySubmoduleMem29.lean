module
public import Proofs.WittVector.WittMvpolySubmoduleLe26

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem aux_mem_lem_2527 {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def auxDef_6033 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_13604 (m + 1))) := ![aux_sym_3790 p (auxDef_13604 (m + 1)) K 2, aux_sym_3790 p (auxDef_13604 (m + 1)) K 3]

variable (p K m) in
def aux_sym_36 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_13604 (m + 1))) :=
  ![aux_sym_3790 p (auxDef_13604 (m + 1)) K 0 - aux_sym_3790 p (auxDef_13604 (m + 1)) K 2, aux_sym_3790 p (auxDef_13604 (m + 1)) K 1 - aux_sym_3790 p (auxDef_13604 (m + 1)) K 3]

theorem of_witt_lem_14 {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} {g : ℤ} {a b : WittVector p S} (ha : aux_sym_6310.aux_sym_3264 Φ g m a)
    (hb : aux_sym_6310.aux_sym_3264 Φ g m b) : aux_sym_6310.aux_sym_3264 Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.aux_sym_191

theorem of_finset_lem_316 {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ K (m + 1) T) 1 m (aux_sym_3790 p (auxDef_13604 (m + 1)) K l) := by
  intro j hj
  have hd : auxDef_13604 (m + 1) l = m + 1 := ite_eq_right hl
  simp only [aux_sym_3790, WittVector.coeff_mk, show j < auxDef_13604 (m + 1) l by omega, ↓reduceDIte]
  exact aux_mem_lem_2527 _ _ (by simp [aux_sym_6278, h, hd])

theorem of_finset_lem_164 {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ K (m + 1) T) 0 m (aux_sym_3790 p (auxDef_13604 (m + 1)) K l) := by
  intro j _
  by_cases hj : j < auxDef_13604 (m + 1) l
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact aux_mem_lem_2527 _ _ (by simp [aux_sym_6278, h])
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem ring_hom_finset_lem {y : aux_sym_3628 p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef _ K (m + 1) Finset.univ y) (-1) m
      (aux_sym_3790 p (auxDef_13604 (m + 1)) K l - aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) y l) := by
  intro j hj
  have hd : auxDef_13604 (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (aux_sym_79 (auxDef_13604 (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) y l) = aux_sym_3628.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [aux_sym_3628.map, WittVector.map_coeff]; exact (aux_sym_79 _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (aux_sym_3790 p _ K l)).coeff i =
      ((aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) y + aux_sym_3790 p (auxDef_13604 (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [aux_sym_3790, WittVector.coeff_mk, show i < auxDef_13604 (m + 1) l by omega, ↓reduceDIte]
      exact aux_lem_23598 _ _
  have hc : τ ((aux_sym_3790 p _ K l - aux_sym_3628.map C y l).coeff j) = (aux_sym_3790 p (auxDef_13604 (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine aux_sym_6310.witt_coeff_iff_lem_4.mp ?_ j hj
    rw [map_sub, aux_sym_6310.witt_coeff_iff_lem_4.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [aux_sym_3790, WittVector.coeff_mk, show j < auxDef_13604 (m + 1) l by omega, ↓reduceDIte]
  exact aux_mem_lem_2527 _ _ (by simp [aux_sym_6278, hd])

theorem finset_lem_65 (l : Fin 2) : aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ K (m + 1) Finset.univ) 1 m (auxDef_6033 p K m l) := by
  fin_cases l
  exacts [of_finset_lem_316 (l := 2) (by decide) (Finset.mem_univ _),
    of_finset_lem_316 (l := 3) (by decide) (Finset.mem_univ _)]

theorem of_finset_lem_16 {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ K (m + 1) T) 0 m (auxDef_6033 p K m l) := by
  fin_cases l
  exacts [of_finset_lem_164 (l := 2) h2, of_finset_lem_164 (l := 3) h3]

theorem finset_lem_45 (l : Fin 2) : aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ K (m + 1) Finset.univ) 1 m (aux_sym_36 p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    of_witt_lem_14 (of_finset_lem_316 (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (aux_sym_6310.aux_sym_3264.mono (aux_sym_6310.aux_mono_lem_153 _) (of_finset_lem_316 hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem aux_lem_29237 (l : Fin 2) : aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ K (m + 1) {4, 5, 6}) 0 m (aux_sym_36 p K m l) := by
  fin_cases l
  exacts [of_witt_lem_14 (of_finset_lem_164 (l := 0) (by decide)) (of_finset_lem_164 (l := 2) (by decide)),
    of_witt_lem_14 (of_finset_lem_164 (l := 1) (by decide)) (of_finset_lem_164 (l := 3) (by decide))]

theorem finset_lem_31 {y : aux_sym_3628 p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef _ K (m + 1) Finset.univ y) (-1) m (aux_sym_36 p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef _ K (m + 1) Finset.univ y) (-1) m (aux_sym_3790 p (auxDef_13604 (m + 1)) K a - aux_sym_3790 p _ K b) := by
    have e : aux_sym_3790 p (auxDef_13604 (m + 1)) K a - aux_sym_3790 p _ K b =
        (aux_sym_3790 p _ K a - aux_sym_3628.map C y a) - (aux_sym_3790 p _ K b - aux_sym_3628.map C y b) := by
      simp only [aux_sym_3628.map, hab]; ring
    rw [e]; exact of_witt_lem_14 (ring_hom_finset_lem ha) (ring_hom_finset_lem hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem aux_mem_lem_1486 (v : Fin 3) {θ : ℝ} {I : aux_sym_87 (auxDef_2553 2 (m + 1))} (hI : θ < aux_sym_377 p 1 I) :
    ev K _ (aux_sym_36 p K m) (monomial I 1) ∈ submoduleFinsetIInfDef p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact mem_of_finset_lem_42 aux_le_lem_5504 (finset_lem_31 (y := wittDef_21 p K (auxDef_9556 v z)) rfl rfl) hI

theorem sum_eq_lem_136 (A : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    aux_sym_240 p K m A = ∑ I ∈ (aux_sym_1175 p _ K A).support,
      ev K _ (auxDef_6033 p K m) (D p K I A) * ev K _ (aux_sym_36 p K m) (monomial I 1) := by
  have e : (![aux_sym_3790 p (auxDef_13604 (m + 1)) K 0, aux_sym_3790 p (auxDef_13604 (m + 1)) K 1] : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_13604 (m + 1)))) =
      auxDef_6033 p K m + aux_sym_36 p K m := by
    funext l; fin_cases l <;> simp [auxDef_6033, aux_sym_36]
  show ev K _ ![aux_sym_3790 p (auxDef_13604 (m + 1)) K 0, aux_sym_3790 p (auxDef_13604 (m + 1)) K 1] A = _
  rw [e]
  exact aux_decl_174 _ _ _ subset_rfl

theorem mem_of_submodule_lem_95 (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (AuxStruct4 K (auxDef_13604 (m + 1)))} {P A : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (hP : P ∈ submoduleDef_45 p _ K 1 μ) (hA : A ∈ submoduleDef_45 p _ K 1 γ)
    (hK : ∀ R, R ∈ submoduleDef_45 p _ K 1 (γ + θ) → R ∈ submoduleDef_41 p _ K (aux_sym_5845 {4, 5, 6}) θ →
      R ∈ submoduleDef_45 p _ K (aux_sym_5845 {0, 1}) (4 * θ) → aux_sym_240 p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : AuxStruct4 K (auxDef_13604 (m + 1))} (hQ : Q ∈ submoduleDef_41 p _ K 1 θ) :
    aux_sym_240 p K m (P * A) * Q ∈ 𝒦 ⊔ (submoduleFinsetIInfDef p K m v (3 * θ) ⊓ aux_sym_8139 p _ K N) := by
  rw [map_mul, mul_assoc, sum_eq_lem_136 A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := aux_sym_377 p 1 I
  set E := ev K _ (auxDef_6033 p K m) (D p K I A)
  set H := ev K _ (aux_sym_36 p K m) (monomial I 1)
  have hD := aux_mem_lem_2196 I hA
  have hE : E ∈ submoduleDef_45 p _ K 1 (γ - d) := by
    simpa only [finset_eq_lem_42, Int.cast_one, one_mul] using aux_mem_lem_1242 aux_le_lem_5504 zero_le_one finset_lem_65 hD
  have hI1 : (monomial I 1 : AuxStruct4 K (auxDef_2553 2 (m + 1))) ∈ submoduleDef_45 p _ K 1 d := aux_sym_6919.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ submoduleDef_45 p _ K 1 d := by
    simpa only [finset_eq_lem_42, Int.cast_one, one_mul] using aux_mem_lem_1242 aux_le_lem_5504 zero_le_one finset_lem_45 hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show aux_sym_240 p K m P * (E * H * Q) = H * (aux_sym_240 p K m P * E * Q) by ring]
      exact aux_mem_lem_383 (aux_mem_lem_1486 v hI) _
    · exact aux_mem_lem_696 (fun _ => le_rfl) (by linarith)
        (aux_mem_lem_2493 (aux_mem_lem_1919 hP) (aux_mem_lem_2493 (aux_sym_3570 hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact aux_mem_lem_966 (fun _ => le_rfl) (by linarith) (aux_mem_lem_736 (aux_mem_lem_2493 (aux_sym_3570 hE hH) hQ))
    · have := aux_mem_lem_2493 (aux_sym_3570 (aux_mem_lem_1242 aux_le_lem_5504 le_rfl (of_finset_lem_16 (by decide) (by decide)) hD)
        (aux_mem_lem_1242 aux_le_lem_5504 le_rfl aux_lem_29237 hI1)) (aux_mem_lem_696 (le_of_finset_lem_17 {4, 5, 6}) le_rfl hQ)
      exact aux_mem_lem_696 (fun _ => le_rfl) (by simp) this
    · have := aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1242 (T := {0, 1}) aux_le_lem_5504 le_rfl (of_finset_lem_16 (by decide) (by decide)) hD)
        (aux_mem_lem_966 (le_of_finset_lem_17 {0, 1}) le_rfl hH)) (aux_mem_lem_736 (aux_mem_lem_696 (le_of_finset_lem_17 {0, 1}) le_rfl hQ))
      exact aux_mem_lem_966 (fun _ => le_rfl) (by push_cast; linarith) this

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
