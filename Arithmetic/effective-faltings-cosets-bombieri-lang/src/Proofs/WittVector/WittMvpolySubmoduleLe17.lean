module
public import Proofs.WittVector.WittMvpolySubmodule53
public import Proofs.WittVector.WittMvpolySubmodule46
public import Proofs.WittVector.WittMvpolySubmodule71

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem aux_le_lem_5842 {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y := by
  intro Q hQ
  rw [aux_sym_6919] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem mem_of_submodule_lem_55 {M : Submodule K (AuxStruct4 K dep)} {x y : AuxStruct4 K dep} {s t : ℝ} (hy : y ∈ submoduleDef_45 p dep K 1 t)
    (hx : x ∈ M * submoduleDef_45 p dep K 1 s) : y * x ∈ M * submoduleDef_45 p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * submoduleDef_45 p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (aux_sym_3570 hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem le_of_submodule_lem_6 {M M' N N' : Submodule K (AuxStruct4 K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ aux_sym_6589 => Submodule.mul_mem_mul (h₁ hu) (h₂ aux_sym_6589)

theorem aux_le_lem_2418 {n : ℕ} {κ : Type} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_5842 (by exact_mod_cast h)))

variable [CharP K p]

theorem aux_le_lem_225 {n : ℕ} {κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    aux_sym_8070 p K n t b r ≤ aux_sym_8070 p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_5842 (by exact_mod_cast h)))

theorem mvpoly_mem_lem_22 {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    aux_sym_2528 p (fun _ : ι => n) K h ∈ submoduleDef_45 p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using aux_sym_5167.aux_sym_10678.AuxNs2143.mvpoly_mem_lem_6 (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem mvpoly_le_of_witt_lem_3 {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      aux_sym_5221 p K n (β := β) den = aux_sym_2528 p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (AuxNs536 K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (AuxNs536 K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (AuxNs536 K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (wittMvpolyRingHomDef p K fun a => aux_sym_3790 p (fun _ : α ⊕ β => n) K (.inl a))) =
        (aux_sym_2528 p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [wittMvpolyRingHomDef, f, aux_sym_2528, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, aux_sym_2528, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem aux_eq_lem_5430 {n : ℕ} {σ α β : Type} (e : σ → α) (Q : AuxNs536 K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [aux_eq_lem_10633, aux_eq_lem_10633, aux_eq_lem_10633, rename_rename]
  rfl

end

theorem aux_lem_15923 : wittMvpolyLinearMapDef_5 := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT h_step_43722 hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, h_step_50015, -⟩ := hT p K n
  obtain ⟨h_step_49857, h_step_52265, -, -, -⟩ := h_step_50015 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨h_step_28145, -, -, h_step_40565, -⟩ := h_step_50015 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', h_step_52050, hI'⟩ := h_step_52265 I
  obtain ⟨h₀, hh₀, hd₀⟩ := mvpoly_le_of_witt_lem_3 (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := aux_sym_5221 p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ submoduleDef_45 p _ K 1 k := by
    rw [hd₀]
    exact aux_le_lem_5842 (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (mvpoly_mem_lem_22 hn _)
  have h_step_51432 : q ∈ submoduleDef_45 p _ K 1 k := h_step_49857 1 k Q (aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 hQ b hb).le.trans hγ)
  have h_step_2481 : a' ∈ submoduleDef_45 p _ K 1 k := h_step_28145 1 k A hA
  have h_step_27621 : pull p K n Sum.inl (aux_sym_2528 p _ K h₀) = d := by rw [h_step_40565, hd₀]
  have h_step_23624 : pull p K n Sum.inl (pull p K n e Q) = q := (aux_eq_lem_5430 e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨aux_sym_10091, hbc⟩ : ∃ aux_sym_10091, aux_sym_10091 = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨aux_sym_4538, aux_sym_7728⟩ : ∃ aux_sym_4538, aux_sym_4538 = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have h_step_3914 : θ ≤ m := by omega
  have h_step_46063 : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have h_step_17349 : θ ≤ b' := h_step_3914.trans h_step_46063
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have h_step_2033 : auxDef_2247 p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have h_step_43286 : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ submoduleDef_45 p _ K 1 b' := by
    refine Submodule.sub_mem _ (aux_le_lem_5842 ?_ (aux_sym_3570 (aux_mem_lem_1507 hdk _) (aux_mem_lem_1507 h_step_51432 _)))
      (aux_le_lem_5842 ?_ (aux_sym_3570 (aux_mem_lem_1507 h_step_2481 _) (aux_mem_lem_1507 hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (aux_sym_2528 p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, h_step_27621, h_step_23624] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have h_step_9111 := hS.aux_sym_8070 b' _ h_step_17349 h_step_43286 h_step_2033
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ aux_sym_4538 * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, aux_sym_7728, pow_add, pow_add]
    ring
  rw [hsplit] at h_step_9111
  have h_step_40226 : d ^ (n * (b' - θ)) * a' ^ m ∈ submoduleDef_45 p _ K 1 aux_sym_10091 := by
    refine aux_le_lem_5842 ?_ (aux_sym_3570 (aux_mem_lem_1507 hdk _) (aux_mem_lem_1507 h_step_2481 _))
    have h1 : n * (b' - θ) * k + m * k ≤ aux_sym_10091 := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have h_step_37396 : θ - 1 + 1 = θ := by omega
  have h_step_34892 : aux_sym_8070 p K n θ b' (rel p K n den num) * submoduleDef_45 p _ K 1 (b' + n * k * b' : ℕ) ≤
      aux_sym_8070 p K n ((θ - 1 + 1 : ℕ) : ℝ) aux_sym_10091 (rel p K n den num) * submoduleDef_45 p _ K 1 aux_sym_10091 := by
    rw [h_step_37396]
    refine le_of_submodule_lem_6 (aux_le_lem_225 _ _ ?_) (aux_le_lem_5842 ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ aux_sym_10091 := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := h_step_43722 hT p K n α β den num k aux_sym_4538 (θ - 1) aux_sym_10091 (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    h_step_40226 (h_step_34892 h_step_9111) (by rw [h_step_52050]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [h_step_37396, ← hd] at hout
  have h_step_7301 : aux_sym_4538 * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : aux_sym_4538 = n * b' + j * m := by
      rw [aux_sym_7728, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel h_step_17349]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, auxDef_11105, ← hm]
    simpa [hb'] using h3
  have h_step_17782 := mem_of_submodule_lem_55 (aux_mem_lem_1507 hdk (E - aux_sym_4538 * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_step_7301] at h_step_17782
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine le_of_submodule_lem_6 (sup_le_sup ?_ (aux_le_lem_2418 _ ?_)) (aux_le_lem_5842 ?_) h_step_17782
  · apply le_of_eq
    rw [submoduleLinearMapDef_8, hcast, hY, hm]
  · have h1 : (k + 2) * aux_sym_10091 = auxDef_10033 n k θ a := by rw [auxDef_10033, ← hm, hbc, hb']; ring
    calc aux_sym_10091 ≤ (k + 2) * aux_sym_10091 := Nat.le_mul_of_pos_left aux_sym_10091 (by omega)
      _ = auxDef_10033 n k θ a := h1
      _ ≤ auxDef_10033 n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * aux_sym_10091 = auxDef_10033 n k θ a := by rw [auxDef_10033, ← hm, hbc, hb']; ring
    have h_step_43702 : E = aux_sym_4538 * θ + (E - aux_sym_4538 * θ) := (Nat.add_sub_cancel' h_step_7301).symm
    have h2 : ((k + 2) * aux_sym_10091 + k * aux_sym_4538 * θ : ℕ) + (E - aux_sym_4538 * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * aux_sym_10091 + k * aux_sym_4538 * θ + (E - aux_sym_4538 * θ) * k = auxDef_10033 n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [h_step_43702]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end aux_sym_5167.aux_sym_10678.AuxNs2322
