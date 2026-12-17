import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Matrix.MatrixComplexEq9
import Proofs.Matrix.MatrixLinearMapComplexNeZero
import Proofs.Matrix.MatrixSubmoduleRingHomMem
set_option autoImplicit false

open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix
namespace aux_sym_3085.P.aux_sym_87
variable {g : ℕ}

theorem aux_decl_292 {a : V (Fin g)} (h : a ∈ aux_sym_5109 g) : ∃ l, aux_sym_5846 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by ext <;> simp [aux_sym_5846]⟩
  | add _ _ _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨l + l', by ext <;> simp [aux_sym_5846]⟩
  | neg _ _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [aux_sym_5846]⟩

theorem int {a b : V (Fin g)} (h : a ∈ aux_sym_5109 g) (k : b ∈ aux_sym_5109 g) : ∃ n : ℤ, sym a b = n := by
  obtain ⟨l, rfl⟩ := aux_decl_292 h
  obtain ⟨l', rfl⟩ := aux_decl_292 k
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [sym, aux_sym_5846, dotProduct]⟩

theorem aux_sym_138 {b : V (Fin g)} {n : ℕ} (z : n ≠ 0) (h : n • b ∈ aux_sym_5109 g) : ∃ a, aux_sym_1701.aux_sym_152 a = b := by
  obtain ⟨l, e⟩ := aux_decl_292 h
  have z' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨(fun i => l.1 i / n, fun i => l.2 i / n), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have : (l.1 i : ℝ) = n • b.1 i := congrFun (congrArg Prod.fst e) i
    simp [aux_sym_1701.aux_sym_152, this, z']
  · have : (l.2 i : ℝ) = n • b.2 i := congrFun (congrArg Prod.snd e) i
    simp [aux_sym_1701.aux_sym_152, this, z']

theorem aux_sym_115 {a : V (Fin g)} (h : ∀ b, sym a b = 0) : a = 0 :=
  Prod.ext (dotProduct_self_eq_zero.1 (by simpa [sym] using h (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [sym] using h (a.2, 0)))

end aux_sym_3085.P.aux_sym_87

open aux_sym_3085 aux_sym_3085.P.aux_sym_87 in
theorem aux_sym_3085.P.aux_sym_176 (aux_sym_1707 : aux_sym_3085.complexDef_511) (aux_sym_8675 : aux_sym_3085.aux_sym_4394) (aux_sym_1796 : aux_sym_3085.auxDef_8021) (alg : aux_sym_3085.auxDef_9491) (aux_sym_6683 : aux_sym_3085.auxDef_5761) (aux_sym_8060 : aux_sym_3085.auxDef_2992) : aux_sym_3085.auxDef_11167 := by
  intro K _ A m c s T _ x τ ρ p ψ _ f C ind ⟨N, hN, aux_sym_10448⟩ P
  obtain ⟨H, ϑ, aux_sym_6746, hs, ne, val, inj, -⟩ := s.emb.aux_sym_5344
  have aux_sym_10261 := s.emb.base
  have aux_sym_6786 : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ}, aux_sym_4990 Ω → Function.Surjective (aux_sym_5201 Ω) := fun q => q.aux_lem_29120.elim fun E e => e ▸ E.surjective
  have aux_sym_7789 : ∀ {h : ℕ} {Ω : Matrix (Fin h) (Fin h) ℂ} {N : Matrix (Fin h) (Fin A.dim) ℂ} {ϑ : (Fin A.dim → ℂ) → aux_sym_6119 (Fin h) 4 → ℂ}, aux_sym_4990 Ω →
      (∀ z b, aux_sym_5201 Ω b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • aux_sym_317 4 Ω b) → ∀ z, ϑ z ≠ 0 := fun q v z => by
    obtain ⟨b, r⟩ := aux_sym_6786 q _
    obtain ⟨κ, k, t⟩ := v z b r
    rw [t]
    exact smul_ne_zero k (q.aux_ne_zero_lem_1108 ⟨2, rfl⟩ (by norm_num) b)
  obtain ⟨E, hE⟩ := s.emb.tr.sg.aux_lem_29120
  have aux_sym_9551 : ∀ z, aux_sym_5201 s.X.Ω (E.symm z) = z := fun z => (congrFun hE _).symm.trans (E.apply_symm_apply z)
  have hb : ∀ l ∈ s.Λ, ∃ b ∈ aux_sym_5109 _, aux_sym_5201 s.W b = N *ᵥ l := fun l m => (aux_sym_6786 s.aux_sym_5355.sg (N *ᵥ l)).imp fun b q =>
    ⟨(QuotientAddGroup.eq_zero_iff b).1 ((ind N hN l 0 b ((aux_sym_10261.ker.1 l).2 m) q).symm.trans (by rw [map_zero, map_zero])), q⟩
  obtain ⟨H', h_step_43419, h_step_37875, hs', v'⟩ := aux_sym_1796 _ _ s.Λ s.W N s.aux_sym_5355.sg hb
  have hz : ∀ z w, (star w ⬝ᵥ H *ᵥ z).im = sym (E.symm z) (E.symm w) := fun z w => by rw [← hs, aux_sym_9551, aux_sym_9551, aux_sym_106]
  obtain ⟨Ω, N', n, sg, dt, n0, aux_sym_5336, aux_sym_5555, h2⟩ := aux_sym_1707 _ s.Λ ((16 * C + 1) • H - H') aux_sym_10261.aux_sym_5846 (aux_decl_266 (16 * C) (aux_sym_6746.aux_sym_233 aux_sym_10261.aux_sym_5846 fun e => ne 0 (congrFun e 0)).1 (fun z q =>
      E.symm.map_eq_zero_iff.1 (aux_sym_115 fun b => by rw [← E.symm_apply_apply b, ← hz, q, dotProduct_zero, Complex.zero_im])) h_step_37875.aux_sym_8293 fun z => by
      obtain ⟨b, r⟩ := aux_sym_6786 s.aux_sym_5355.sg (N *ᵥ z)
      obtain ⟨b', r'⟩ := aux_sym_6786 s.aux_sym_5355.sg (N *ᵥ (Complex.I • z))
      have t := aux_sym_10448 (E.symm z) (E.symm (Complex.I • z)) b b' (by rw [aux_sym_9551, aux_sym_9551]) (by rw [aux_sym_9551, r]) (by rw [aux_sym_9551, r'])
      refine (hs' _ _ _ _ r' r).trans_le ?_
      rw [hz]
      push_cast
      linarith) fun l q l' q' => by
    obtain ⟨b, o, r⟩ := hb l q
    obtain ⟨b', o', r'⟩ := hb l' q'
    obtain ⟨i, e⟩ := int o o'
    obtain ⟨i', e'⟩ := int (s.emb.tr.ker.1 ((s.emb.aux_sym_8744.1 (E.symm l)).1 ((aux_sym_9551 l).symm ▸ q))) (s.emb.tr.ker.1 ((s.emb.aux_sym_8744.1 (E.symm l')).1 ((aux_sym_9551 l').symm ▸ q')))
    have t := hs' _ _ _ _ r r'
    rw [aux_sym_106] at t
    refine ⟨(16 * C + 1) * i' - 16 * i, ?_⟩
    rw [aux_sym_106, (aux_sym_378 _ _ _ _ _).2, t, hz, e, e']
    push_cast
    ring
  obtain ⟨E', h_step_42058⟩ := sg.aux_lem_29120
  obtain ⟨j, hj⟩ : ∃ j : V (Fin A.dim) →+ AuxStruct232 (aux_sym_7835 A) s.e, ∀ a, j a = s.j (E.symm (N' *ᵥ aux_sym_5201 Ω a)) :=
    ⟨AddMonoidHom.mk' (fun a => s.j (E.symm (N' *ᵥ aux_sym_5201 Ω a))) fun a b => by rw [← h_step_42058, map_add, mulVec_add, map_add, map_add], fun _ => rfl⟩
  have aux_sym_3336 : ∀ a, j a = 0 ↔ N' *ᵥ aux_sym_5201 Ω a ∈ s.Λ := fun a => by rw [hj, ← s.emb.aux_sym_8744.1, aux_sym_9551]
  obtain ⟨U, t, w, N₀, ex, d₀, h₀⟩ := s.emb.tr.exp
  obtain ⟨M, _, X, π, e, -⟩ := aux_sym_8675 K (aux_sym_7835 A) s.e s.ε _ Ω j s.aux_sym_5355.ex ⟨s.emb.tr.dim, sg, ⟨fun a h => aux_sym_5336 a ((aux_sym_3336 a).1 h), n, n0, fun l h => (aux_sym_3336 _).2 (aux_sym_5555 l h)⟩,
    U, t, w, N₀ * N', ex, (det_mul N₀ N').trans_ne (mul_ne_zero d₀ dt), fun a => by rw [hj, h₀, aux_sym_9551, mulVec_mulVec]⟩
  obtain ⟨-, T', _, x', τ', ρ', p'⟩ := aux_sym_8060 _ s.e Ω X.c s.ε X.θ (e ▸ X.aux_sym_5355)
  have aux_sym_1850 : ∀ z, N' *ᵥ (N'⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, mul_nonsing_inv _ dt.isUnit, one_mulVec]
  obtain ⟨H₂, h_step_9030, h_step_55962, hs₂, v₂⟩ := aux_sym_1796 _ _ s.Λ Ω N'⁻¹ sg fun l m => (aux_sym_6786 sg _).imp fun b q => ⟨aux_sym_5336 b (by rwa [q, aux_sym_1850]), q⟩
  have al := alg _ _ s.e s.Λ s.u aux_sym_10261 _ _ H H₂ ϑ h_step_9030 s.y aux_sym_6746 h_step_55962 (fun z => ⟨ne z, aux_sym_7789 sg v₂ z⟩) val inj fun z i i0 q => by
    obtain ⟨b, r⟩ := aux_sym_6786 sg (N'⁻¹ *ᵥ z)
    obtain ⟨κ, -, k⟩ := v₂ z b r
    obtain ⟨a, rfl⟩ := aux_sym_138 (b := b) i0 (aux_sym_5336 _ (by rwa [← h_step_42058, map_nsmul, h_step_42058, r, mulVec_smul, aux_sym_1850]))
    obtain ⟨c', k'⟩ := p'.val _ _ (p'.tor a)
    exact ⟨κ * c', x' (τ' a), by rw [k, k', smul_smul]⟩
  choose z hz' using aux_sym_10261.aux_sym_1139
  choose c' y hy using fun a => al _ a (hz' a)
  have q := aux_sym_6683 _ _ s.e s.Λ s.u aux_sym_10261 _ _ _ H' H₂ H (x ∘ f) y s.y 16 (16 * (16 * C + 1)) ⟨h_step_43419, h_step_37875, aux_sym_7789 s.aux_sym_5355.sg v', fun z a o => by
      obtain ⟨b, r⟩ := aux_sym_6786 s.aux_sym_5355.sg (N *ᵥ z)
      obtain ⟨κ, -, k⟩ := v' z b r
      obtain ⟨c', k'⟩ := p.val _ _ (ind N hN z a b o r)
      exact ⟨κ * c', by rw [k, k', smul_smul]; rfl⟩⟩ ⟨h_step_9030, h_step_55962, aux_sym_7789 sg v₂, fun w a o => by
      obtain ⟨χ, -, k⟩ := h_step_55962.aux_sym_5201 (w - z a) ((aux_sym_10261.ker.1 _).1 (by simpa using s.u.sub_mem o (hz' a)))
      have := k (z a)
      rw [add_sub_cancel, hy, smul_smul] at this
      exact ⟨_, this⟩⟩ ⟨ϑ, aux_sym_6746, ne, val⟩ (by
      have : H₂ = 16 • ((16 * C + 1) • H - H') := aux_sym_3085.P.aux_sym_87.ext fun z w => by
        obtain ⟨b, r⟩ := aux_sym_6786 sg (N'⁻¹ *ᵥ z)
        obtain ⟨b', r'⟩ := aux_sym_6786 sg (N'⁻¹ *ᵥ w)
        refine (hs₂ _ _ _ _ r r').trans ?_
        rw [(aux_sym_378 _ _ 0 _ _).1, h2, r, r', aux_sym_1850, aux_sym_1850, aux_sym_106, Nat.cast_ofNat]
      rw [this, smul_sub, mul_smul, add_sub_cancel]) P
  have r : aux_sym_7115 (ht ∘ x ∘ f) P = aux_sym_7115 (ht ∘ x) (f P) := by simp only [aux_sym_7115, Function.comp_apply, map_nsmul]
  rw [r] at q
  push_cast at q
  linarith
