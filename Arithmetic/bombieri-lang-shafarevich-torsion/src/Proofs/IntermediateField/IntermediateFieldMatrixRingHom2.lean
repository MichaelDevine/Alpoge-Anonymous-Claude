import Proofs.MvPolynomial.MvpolyPolyMatrixEq26
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}

theorem complex_analytic_lem_120 (j : Bool) (v : complexDef_360 (g + g)) : AnalyticAt ℂ (auxDef_10143 j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [auxDef_10143, aux_sym_1184, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem of_complex_lem_222 (H : auxDef_11178) (aux_sym_1543 : auxDef_3082) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → complexDef_360 g} {c₀ : aux_sym_6119 g M}
    (hβ : AnalyticOnNhd ℂ β AuxNs14) (h : ∀ u ∈ AuxNs14, sym (β u) ∈ aux_sym_5808 g ∧ aux_sym_9136 M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, aux_sym_177 M c₀ (sym (β u)) c ∈ aux_sym_4464 (aux_sym_7026 r y u)) {l : ℕ} (hl : 0 < l) (a : AuxStruct24 g) :
    aux_sym_9484 r y fun u => aux_decl_215 l c₀ (sym (β u)) a := by
  refine aux_iff_lem_1464.2 ⟨fun u hu => ((aux_sym_1543 g _ _ (h u hu).1).comp (hβ u hu)).div ((aux_sym_1543 g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (aux_mem_lem_1469 hM h4 (by omega) (aux_lem_4344 H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [aux_eq_lem_9114 hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (aux_sym_3096.aux_mem_lem_207 (aux_sym_7026 r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem aux_sym_3283 (H : auxDef_11178) (aux_sym_1543 : auxDef_3082) : auxDef_9132 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ AuxNs14, ∀ i, (β u).2 i ∈ aux_sym_4464 (aux_sym_7026 r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.aux_sym_8060 _ (B.2 u hu)
    have a' : aux_sym_7026 r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact aux_sym_3096.aux_iff_lem_386.2 fun O h h' => aux_sym_3096.aux_iff_lem_386.1 (mem_of_ring_hom_complex_lem_14 φ (hξ i)) O (fun k => by simpa only [eq_of_complex_lem_1012] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => auxDef_10143 j (β u).1) AuxNs14 := fun j u hu =>
    (complex_analytic_lem_120 j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => aux_iff_lem_1464.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨of_complex_lem_222 H aux_sym_1543 hM h4 (h2 false) (fun u hu => ?_) hl a, of_complex_lem_222 H aux_sym_1543 hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.aux_sym_8060 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.aux_sym_8060 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : AuxStruct24 g → L}
theorem eq_of_ring_hom_complex_lem_73 (H : auxDef_11178) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g)
    (h1 : ∀ k, j (ζ k) = aux_sym_10798 (2 * l) k) (h2 : ∀ a, j (U a) = aux_decl_215 l c₀ τ a) {x : aux_sym_6119 g M → L}
    (h3 : ∀ c, j (x c) = aux_sym_177 M c₀ τ c) : aux_sym_10109 (2 * (l : ℤ)) ζ U ∧
      ∀ (b : AuxStruct24 g) (c : aux_sym_6119 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨aux_sym_6397.of_ring_hom_lem_185 j j.injective (by simp only [h1, h2]; exact aux_lem_4344 H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, aux_eq_lem_9114 hM hl hc])⟩
theorem aux_lem_21878 (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : aux_sym_10109 (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : AuxStruct24 g) (c : aux_sym_6119 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → aux_sym_4240 T (U ((l : ℤ) • b)) D B) :
    (∀ k, aux_sym_4240 T (ζ k) 0 1) ∧ ∀ a, aux_sym_4240 T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := aux_mem_lem_1469 hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ aux_sym_4464 T := fun a => aux_mem_lem_694 (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : aux_sym_4464 T →+* ℂ, aux_sym_10109 (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [aux_sym_3096.aux_lem_9595 φ (a3 _), aux_sym_3096.aux_lem_9595 φ (aux_sym_3096.aux_mem_lem_2043 (a1 _))]
    exact aux_sym_6397.of_ring_hom_lem_171 (aux_sym_6397.of_ring_hom_lem_185 (aux_sym_4464 T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : aux_sym_4464 T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (aux_sym_6397.aux_eq_lem_25 (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := aux_sym_6397.aux_decl_198 (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := aux_eq_lem_4983 hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := aux_eq_lem_15416 (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, aux_sym_3096.aux_lem_585 φ (natCast_mem _ _) (a3 a), aux_sym_3096.aux_eq_lem_4, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem mem_of_intermediate_field_lem_18 {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : aux_sym_10109 (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : aux_sym_6975 g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), aux_sym_6397.aux_eq_lem_6015 S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (aux_sym_6397.aux_eq_lem_7851 S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.aux_sym_5201]
  exact mul_mem (a2 _) (h2 b)
end
theorem aux_le_lem_444 (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := AuxNs6879.aux_lem_31648 (by positivity) (AuxNs6879.aux_sym_611 hW (Nat.cast_nonneg l) (AuxNs6879.aux_le_lem_10351 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_le_lem_10351 hW (m + 1)) (AuxNs6879.aux_lem_19528 hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast AuxNs6879.aux_sym_4375 hW (AuxNs6879.aux_lem_19528 hW (AuxNs6879.aux_le_lem_10351 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem aux_sym_10045 (H : auxDef_11178) : intermediateFieldComplexCardDef := by
  intro g M m n h_step_17156 hM
  obtain ⟨c, hc⟩ := aux_le_lem_444 g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G aux_sym_5412 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h_step_17156
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := eq_of_ring_hom_complex_lem_73 H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := eq_of_ring_hom_complex_lem_73 H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := aux_lem_21878 hM h4 hl (aux_sym_6397.aux_lem_15725 s1 N) fun b c hc => by rw [s2 b c hc]; exact aux_sym_5412.hs _
  obtain ⟨-, p'⟩ := aux_lem_21878 hM h4 hl (aux_sym_6397.aux_lem_15725 t1 N) fun b c hc => by rw [t2 b c hc]; exact aux_sym_5412.hs _
  obtain ⟨n1, aux_sym_6544⟩ := hc X l hX
  have aux_sym_1186 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two aux_sym_6544
  let x : (Fin m ⊕ Unit) ⊕ ((aux_sym_6975 g → Fin (4 * l)) ⊕ (aux_sym_6975 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (AuxNs187 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (AuxNs187 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a aux_sym_5412.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := mem_of_intermediate_field_lem_18 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, aux_sym_5404⟩ := mem_of_intermediate_field_lem_18 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ aux_sym_5412.pos (hx (.inl (.inl i))), aux_sym_8407 k, aux_sym_6691 a, aux_sym_5404 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (aux_sym_5412.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) aux_sym_1186
    · exact (p' _).mono (by omega) aux_sym_1186

end aux_sym_9078.aux_sym_6091.R
