import Proofs.WittVector.WittMvpolyMatrix62
import Proofs.WittVector.WittRingHomPrimeEq2
import Proofs.WittVector.WittMvpolyAlgHom5
import Foundations.WittVector.WittMvpolyPoly2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def auxDef_10656 (Φ : aux_sym_6310.aux_sym_6440 S) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem aux_mono_lem_61 {Φ : aux_sym_6310.aux_sym_6440 S} (hm : Monotone Φ.F) : Monotone (auxDef_10656 (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem witt_ring_hom_lem_16 {p : ℕ} [Fact p.Prime] {Φ : aux_sym_6310.aux_sym_6440 S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : aux_sym_6310.aux_sym_3264 Φ γ m a) : aux_sym_6310.aux_sym_3264 (auxDef_10656 (σ := σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem finsupp_eq_lem_26 {N m : ℕ} (j₁ j₂ : Fin N) (I : aux_sym_87 fun _ : Fin 2 => m +
    1) :
    aux_sym_377 p 1 (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I) = aux_sym_377 p 1 I := by
  unfold aux_sym_377
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem aux_le_lem_5842 {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : submoduleDef_45 p dep K 1 γ ≤ submoduleDef_45 p dep K 1 γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_le_lem_6839 {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    submoduleDef_45 p dep K 1 γ * submoduleDef_45 p dep K 1 γ' ≤ submoduleDef_45 p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => aux_sym_3570 ha hb

private theorem aeval_of_mvpoly_lem_6 {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have aux_sym_8921 : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, aux_sym_8921] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section h_step_55192
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem of_mvpoly_lem_300 {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : aux_sym_3628 p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (aux_sym_2528 p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [aux_sym_2528, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι
      => m + 1) := by
    simp [aux_sym_3790]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) u _)

private theorem coeff_eq_of_witt_lem_32 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end h_step_55192

def mvpolyPrimeDef_21 : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : AuxStruct4 K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ submoduleDef_85 p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ aux_sym_2528 p _ K h ∈ aux_sym_7393 p (4 * m + 3) Q

theorem aux_lem_28455 (h_step_4305 : mvpolyPrimeDef_21) (hC : wittMvpolySubmoduleDef_6) (hR : wittPrimeFinsetDef_4) (hE :
    wittMvpolyPrimeDef_57) (hI :
    primeDef_132) : wittMvpolySubmoduleDef_27 := by
  intro p _ K _ _ _ ι _ _ N m aux_sym_9779 y hN hy hp P₀ γ hP0 h_step_6470 hγ aux_sym_8611 hNN j₁ j₂ hj
  have h_step_33748 : Monotone (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := AuxNs2270.aux_mono_lem_158
  obtain ⟨huni, h_step_3371, h_step_36098, aux_sym_10077⟩ := hR p K ι N m y hN hy
  choose! c h_step_51065 h_step_49815 hc0 using fun j (h : j ≠ j₁) => aux_sym_10077 j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := wittMatrixDetDef_4 p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set h_step_19399 := wittFinsetCoeffDef_3 p (m + 1) ξ with h_step_55180
  let s : Fin N → WittVector p (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 K fun _ : ι => m +
      1)) :=
    aux_sym_3790 p (fun _ : Fin N => m + 1) (AuxStruct4 K fun _ : ι => m + 1)
  let h_step_9853 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let aux_sym_10237 : WittVector p (AuxStruct4 K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 K fun _ : ι =>
      m + 1)) :=
    fun b => aux_sym_10237 (c j₂ b) + ∑ j ∈ h_step_9853, aux_sym_10237 h_step_19399 * s j * aux_sym_10237 (c j b)
  let z := wittMvpolyRingHomDef_8 p K (aux_sym_384 fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = aux_sym_10237 (∑ b, c j₂ b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ h_step_9853, aux_sym_10237 h_step_19399 * s j * aux_sym_10237 (∑ b, c j b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, wittMvpolyRingHomDef_8, a, aux_sym_10237, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have h_step_12371 : ∀ j ∈ h_step_9853, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have h_step_53800 : z j₂ = aux_sym_10237 ξ := by
    rw [hz, h_step_49815 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j h_step_42856 => ?_, add_zero]
    rw [h_step_49815 j (h_step_12371 j h_step_42856).1 j₂ hj.symm, if_neg (Ne.symm (h_step_12371 j h_step_42856).2), map_zero, mul_zero]
  have h_step_49849 : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = aux_sym_10237 (ξ * h_step_19399) * s i := by
    intro i hi1 aux_sym_3241
    rw [hz, h_step_49815 j₂ hj.symm i hi1, if_neg aux_sym_3241, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [h_step_49815 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j h_step_42856 hji
      rw [h_step_49815 j (h_step_12371 j h_step_42856).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro h_step_9622
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, aux_sym_3241⟩) h_step_9622
  have hs : ∀ v : aux_sym_384 (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, aux_sym_3790, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have aux_sym_1439 : ∀ v : aux_sym_384 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [h_step_49849 _ h1 h2]
    simp only [aux_sym_10237]
    rw [coeff_eq_of_witt_lem_32 (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        aux_sym_6310.witt_coeff_eq_lem_31, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (aux_lem_24463 p _ (m + 1) ξ j hj)
  have h_step_34844 : ∀ x, WittVector.map constantCoeff (aux_sym_10237 x) = x := by
    intro x
    ext n
    simp [aux_sym_10237, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, aux_sym_3790, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := AuxStruct4 K fun _ : ι => m + 1) _
    · exact map_zero _
  have h_step_39176 : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * aux_sym_3790 p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, h_step_34844, map_sum]
    simp only [map_mul, h_step_34844, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h_step_16436 := h_step_3371 j₁
  have aux_sym_9449 : t ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using h_step_16436 0 (Nat.zero_le _)
  have h_step_48432 : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m h_step_19399 := by
    rw [h_step_55180, wittFinsetCoeffDef_3]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (aux_sym_6310.aux_sym_3264.aux_sym_8355 (p := p) (m := m) aux_sym_9449).pow (m + 1 - 1 - i)
    have hsub : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact h_step_16436.add (aux_sym_6310.aux_sym_3264.aux_sym_8355 aux_sym_9449).aux_sym_191
    have h2 := hsub.aux_sym_191.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).aux_lem_439 (by rw [← add_mul, ← Nat.cast_add, e])
  have h_step_52889 : ∀ j, aux_sym_6310.aux_sym_3264 (auxDef_10656 (σ := aux_sym_384 fun _ : Fin N => m + 1)
      (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : aux_sym_384 fun _ : Fin N => m + 1) (β : aux_sym_87 fun _ : Fin N => m + 1),
        (X v : MvPolynomial (aux_sym_384 fun _ : Fin N => m + 1) (AuxStruct4 K fun _ : ι => m + 1)).coeff β ∈
          (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, aux_sym_3790, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, aux_sym_6310.aux_sym_3264 (auxDef_10656 (σ := aux_sym_384 fun _ : Fin N => m + 1)
      (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := aux_mono_lem_61 (σ := aux_sym_384 fun _ : Fin N => m + 1) h_step_33748
    refine aux_sym_6310.aux_sym_3264.add ?_ (aux_sym_6310.aux_sym_3264.aux_sym_39 fun j h_step_42856 => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (witt_ring_hom_lem_16 (h_step_51065 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((witt_ring_hom_lem_16 h_step_48432).mul (h_step_52889 j)).mul (witt_ring_hom_lem_16 (h_step_51065 j (h_step_12371 j h_step_42856).1 b))).aux_lem_439 (by
        push_cast; ring)
  obtain ⟨h_step_52025, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, h_step_29201, h_step_22912, hPb⟩ := hex hP0
  set w := auxDef_7581 m j₁ j₂ p b₀ with hw
  set aux_sym_5800 := coeffDef_38 m j₁ j₂ K b₀ P₀ with h_step_45852
  let u : Fin 2 → WittVector p (AuxStruct4 K fun _ : ι => m + 1) := ![∑ b, c j₂ b * aux_sym_3790 p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : aux_sym_87 fun _ : Fin 2 => m + 1, aux_sym_377 p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ aux_sym_5800) ∈
        aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (AuxStruct4 K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ h_step_29201 h_step_22912 u t z (by
        simpa [u] using h_step_39176)
      (by simpa [u, aux_sym_10237] using h_step_53800) aux_sym_1439 I₂
    rw [← hw, ← h_step_45852] at key
    rw [← key]
    refine hC p K ι N m y _ γ aux_sym_8611 ?_ ?_ (aux_sym_384 fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := aux_mem_lem_504 (ω := 1) (Finsupp.mapDomain (auxDef_3658 m j₁ j₂) I₂) h_step_6470
      refine aux_sym_6919.2 fun a' ha' => ?_
      rw [aux_iff_lem_956.1 h1 a' ha']
      have := aux_le_lem_931 (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (auxDef_3658 m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [finsupp_eq_lem_26]; exact hI₂)
  have hγ' := h_step_52025 b₀ γ h_step_29201 h_step_6470
  rw [← hw, ← h_step_45852] at hγ'
  have h_step_40546 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := h_step_40546.ne'
  have h_step_53492 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← aux_iff_lem_956.1 hγ' a' ha']
    exact aux_le_lem_931 (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, h_step_10399, hδ₀, h_step_11868⟩ :=
    h_step_4305 m aux_sym_9779 p ((Nat.le_add_right _ _).trans_lt hp) K aux_sym_5800 _ hPb hγ' (by linarith)
  have hgr := submodule_le_lem_8 hγ' (mem_of_mvpoly_lem_114 (fun _ => Nat.le_add_left 1 m) h_step_10399) h_step_11868
  have hu : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show aux_sym_6310.aux_sym_3264 _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁))
      exact aux_sym_6310.aux_sym_3264.aux_sym_39 fun b _ => ((h_step_51065 j₂ hj.symm b).mul (huni _)).aux_lem_439
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show aux_sym_6310.aux_sym_3264 _ ((N : ℕ) : ℤ) m ξ
      exact h_step_16436.mono h_step_33748 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have h_step_7688 : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (aux_sym_2528 p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : aux_sym_87 fun _ : Fin 2 => m + 1, aux_sym_377 p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ submoduleDef_45 p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I aux_sym_5800 * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ aux_sym_5800 * A) ∈
        aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (aux_le_lem_6839 _ _ hb)) h3
    exact hsub hgr
  have aux_sym_398 : ev K (fun _ : Fin 2 => m + 1) u (aux_sym_2528 p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j₂), aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y
          j₁)] h₀ := by
    rw [of_mvpoly_lem_300]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * aux_sym_3790 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j₂)
      rw [hc0 j₂ hj.symm, h_step_36098 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j₁)
      rw [h_step_36098 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have aux_sym_3024 := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with h_step_24047
  have h_step_37703 : w ≤ aux_sym_9779 * p ^ m := by
    have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_step_40546 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ aux_sym_9779 := by linarith
    rw [div_le_iff₀ aux_sym_6094] at h1
    exact_mod_cast h1
  have h_step_44238 : (m + 1) * w ≤ (m + 1) * (aux_sym_9779 * p ^ m) := Nat.mul_le_mul_left _ h_step_37703
  have aux_sym_4735 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * aux_sym_9779 := by
    have e : p ^ m * ((m + 1) * aux_sym_9779 + 1) = (m + 1) * (aux_sym_9779 * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * aux_sym_9779 + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm aux_sym_3024
      generalize p ^ m * E = aux_sym_2723 at hdm ⊢
      generalize (m + 1) * (aux_sym_9779 * p ^ m) = Y at h_step_44238 ⊢
      generalize (m + 1) * w = X at hdm h_step_44238
      generalize p ^ m = P at hdm aux_sym_3024 hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm aux_sym_3024
      generalize p ^ m * E = aux_sym_2723 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm aux_sym_3024 hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm aux_sym_3024
      generalize p ^ m * E = aux_sym_2723 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm aux_sym_3024 hP ⊢
      omega
  obtain ⟨aux_sym_4735, aux_sym_2947, aux_sym_3652⟩ := aux_sym_4735
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aeval_of_mvpoly_lem_6 h_step_10399 _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold auxDef_3779
    generalize (aux_sym_9779 + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * aux_sym_9779 = AuxNs6498 at aux_sym_3652 ⊢
    omega
  · have aux_sym_7858 : ∀ H : MvPolynomial (Fin 2) K, aux_sym_2528 p (fun _ : ι => m + 1) K (aeval ![aux_sym_7919 K y j₁, aux_sym_7919
      K y j₂] H) =
        aeval ![aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j₁), aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have aux_sym_755 : aeval ![aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j₁), aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y j₂), aux_sym_2528 p (fun _ : ι => m + 1) K (aux_sym_7919 K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [aux_sym_7858, map_mul, map_pow, aeval_X, aux_sym_755, ← aux_sym_398]
    simp only [Matrix.cons_val_zero]
    rw [h_step_36098 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel aux_sym_4735, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have aux_sym_6778 : t ^ r ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := AuxNs2270.aux_mem_lem_2684 (fun _ => le_rfl) aux_sym_9449
      rw [AuxNs2270.finset_eq_lem_42, Int.cast_natCast] at h1
      exact aux_mem_lem_1507 h1 _
    have aux_sym_8921 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (auxDef_3018 N m aux_sym_9779 : ℝ) := by
      have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_step_40546 m
      have h_step_12771 : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one aux_sym_6094]
          exact_mod_cast aux_sym_2947.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have h_step_22190 : (m + 1) * (N - 1) * aux_sym_9779 + N * auxDef_3779 m aux_sym_9779 + (N -
          1) ≤ auxDef_3018 N m aux_sym_9779 := by
        unfold auxDef_3018
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have aux_sym_10106 : (m + 1) * (N - 1) * aux_sym_9779 ≤ 4 * N * (m + 1) * aux_sym_9779 := Nat.mul_le_mul_right _ h2
        have h7 : N * auxDef_3779 m aux_sym_9779 ≤ 4 * N * (m +
            1) * auxDef_3779 m aux_sym_9779 := Nat.mul_le_mul_right _ h3
        have h_step_21241 : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (auxDef_3779 m aux_sym_9779 + aux_sym_9779 + 1) =
            4 * N * (m + 1) * auxDef_3779 m aux_sym_9779 + 4 * N * (m + 1) * aux_sym_9779 + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have h_step_12008 : ((((m + 1) * (N - 1) * aux_sym_9779 + N * auxDef_3779 m aux_sym_9779 + (N - 1) : ℕ)) :
          ℝ) ≤ auxDef_3018 N m aux_sym_9779 := by
        exact_mod_cast h_step_22190
      have h_step_23905 : (δ₀ : ℝ) ≤ auxDef_3779 m aux_sym_9779 := by
        have : δ₀ ≤ auxDef_3779 m aux_sym_9779 := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have h_step_34663 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * aux_sym_9779 :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have h_step_9379 : (N : ℝ) * δ₀ ≤ N * auxDef_3779 m aux_sym_9779 := mul_le_mul_of_nonneg_left h_step_23905 (by
          positivity)
      push_cast at h_step_12008 h_step_34663 ⊢
      linarith
    have hle : aux_sym_8611 * (submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        aux_sym_8611 * submoduleDef_45 p (fun _ : ι => m + 1) K 1 (auxDef_3018 N m aux_sym_9779 : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((aux_le_lem_6839 _ _).trans
          (aux_le_lem_5842 aux_sym_8921)) hb)
    have h4 := Submodule.mul_mem_mul h_step_7688 aux_sym_6778
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (aux_sym_2528 p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (aux_sym_2528 p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end aux_sym_4781.AuxNs4098
