import Proofs.Matrix.MatrixDetLinearMap28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 aux_sym_6671.L Matrix Complex
open aux_sym_6671.aux_sym_298 (aux_sym_211)
variable {D : AuxStruct54} {N m e e' : ℕ} {s : AuxStruct23 N} {ι κ : Type}

theorem aux_sym_3590.aux_sym_192 [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : aux_sym_3590 s m e A) (b : ∀ i, aux_sym_995 s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : aux_sym_995 s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .aux_sym_39 _ l (c.trans (aux_sym_995.aux_sym_386 _)) fun k => (a i k).mul (b k)
theorem aux_sym_3590.aux_sym_65 {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : aux_sym_3590 s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → aux_sym_3583 D.n ℂ}
include hn hc l
theorem aux_lem_15204 (a : ∀ i, aux_sym_995 s m e (x · i)) : aux_sym_3590 s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (aux_sym_995.aux_sym_39 Finset.univ l (hn.trans (aux_sym_995.aux_sym_386 _)) fun i => (a i).mul (aux_sym_3590.aux_sym_65 (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem aux_lem_23687 (a : ∀ i, aux_sym_995 s m e (x · i)) : aux_sym_3590 s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ aux_sym_3590 s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → aux_sym_3583 D.n ℂ, (∀ i, aux_sym_995 s m (e + 1) (x · i)) → aux_sym_3590 s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((aux_sym_3590.aux_sym_62 l).add (aux_lem_15204 hn hc l a)).add (((aux_lem_15204 hn hc l a).mul (aux_lem_15204 hn hc l a) l hn).aux_sym_10448 (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [AuxStruct54.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).aux_sym_10448 (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem complex_lem_88 : aux_sym_3590 s m 3 (fun _ => aux_sym_9261 D.L ℂ) ∧ aux_sym_3590 s m (s.b + 6) fun _ => (aux_sym_9261 D.L ℂ)⁻¹ := by
  have a : aux_sym_3590 s m 3 fun _ => aux_sym_9261 D.L ℂ := fun i j => (aux_sym_995.aux_sym_39 Finset.univ l (hn.trans (aux_sym_995.aux_sym_386 _)) fun r =>
    (aux_sym_3590.aux_sym_65 (M := (D.L.c i).map Int.cast) l (hc i)).mul (aux_sym_3590.aux_sym_65 (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [aux_sym_9261, trace, Matrix.mul_apply]
  refine ⟨a, (((a.aux_decl_76 l hn).aux_sym_10448 (c := (aux_sym_9261 D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (aux_sym_9261 D.L ℂ).det = ((aux_sym_9261 D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := det_ne_zero_lem_7 (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem of_complex_lem_153 {σ τ : (Fin N → ℂ) → aux_sym_10920 D (Fin N)} (a : aux_sym_3590 s m e σ) (b : aux_sym_3590 s m e τ) :
    aux_sym_3590 s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ aux_sym_3590 s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : aux_sym_3590 s m (2 * e + 4) fun v => aux_sym_255 (σ v) (τ v) := fun i p =>
    ((aux_lem_15204 hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).aux_sym_192 (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.aux_sym_3327 b).mono le_rfl (by omega)).aux_sym_3327 u, (((b.aux_sym_10448 (by norm_num)).aux_sym_3327 (a.aux_sym_10448 (by norm_num))).mono le_rfl (by omega)).aux_sym_3327
    fun i p => u i p.swap⟩
end

theorem complex_of_det_norm_lem (K : aux_sym_2962.AuxStruct76 D) {s : AuxStruct23 K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : aux_sym_5046 D.n ℂ} (h_step_21921 : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, aux_sym_995 s 3 0 (· p)) (ht : ∀ b, aux_sym_995 s 3 2 (t b))
    (hd : aux_sym_995 s 3 (4 * s.b) fun v => (aux_sym_211 t v).det⁻¹) : aux_sym_3590 s 2 3 (aux_sym_211 t) ∧ aux_sym_3590 s 0 (300 * s.b) (aux_sym_1699 K t ε) ∧ aux_sym_3590 s 0 (300 * s.b) (auxDef_7178 K t ε Ψ) ∧
      (∀ r, aux_sym_3590 s 0 (300 * s.b) fun v => aux_sym_1797 K t ε Ψ v r) ∧ aux_sym_3590 s 0 (300 * s.b) fun v => (aux_sym_1699 K t ε v)ᵀ * aux_sym_9261 D.L ℂ * aux_sym_1699 K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have aux_sym_7933 : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := complex_lem_88 hn hc l
  have p : aux_sym_3590 s 1 (2 * s.b) fun _ => aux_sym_2 K := (k'.mul (aux_sym_3590.aux_sym_65 (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := aux_sym_3590.aux_sym_65 (M := K.B) l fun i j => (hA i j).2
  have E := aux_sym_3590.aux_sym_65 (M := ε) l fun i j => (he i j).1
  have j : aux_sym_3590 s 2 3 (aux_sym_211 t) := fun b q => (ht b).aux_sym_1508 q
  have aux_sym_7167 := j.mono one_le_two le_rfl
  have j' : aux_sym_3590 s 1 (6 * s.b) fun v => (aux_sym_211 t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (aux_sym_7167.aux_decl_76 l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, aux_sym_995 s 1 (7 * s.b) fun v => ((2 : ℂ) • aux_sym_3836 K t v) q := fun q => (((aux_sym_995.aux_sym_39 Finset.univ l (hN.trans (aux_sym_995.aux_sym_386 _))
    fun i => j.aux_sym_1508 j' l n' i i q).aux_sym_10448 (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, aux_sym_3836, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := aux_lem_23687 hn hc l (x := aux_sym_4369 K t) (p.aux_sym_192 c l hN)
  obtain ⟨h3, h4⟩ := aux_lem_23687 hn hc l (x := fun v => K.B *ᵥ v) (B.aux_sym_192 (fun q => (co q).mono l le_rfl) l hN)
  have g : aux_sym_3590 s 1 (37 * s.b) (aux_sym_10943 K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : aux_sym_3590 s 1 (37 * s.b) (complexDef_623 K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := of_complex_lem_153 hn hc l (e := 44 * s.b) ((g.mul (p.mul aux_sym_7167.aux_sym_79 l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : aux_sym_3590 s 1 (2 * (44 * s.b) + 4) (aux_sym_1699 K t ε) := r.aux_sym_3327 (E.mono le_rfl (by omega))
  have G' : aux_sym_3590 s 0 (164 * s.b) (auxDef_7178 K t ε Ψ) := fun i => i.rec (((r'.aux_sym_79.mul k l hn).mul ((g.mul (aux_sym_3590.aux_sym_65 (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.aux_sym_1508 (j'.mono zero_le_one le_rfl) aux_sym_7933 n' q)
    aux_sym_7933 hn).mono le_rfl (by omega), ((G.aux_sym_79.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end aux_sym_4729.AuxNs475.AuxStruct153
