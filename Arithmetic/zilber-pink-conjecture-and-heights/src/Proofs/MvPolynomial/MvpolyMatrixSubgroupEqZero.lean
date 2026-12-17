import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly145
import Proofs.MvPolynomial.MvpolyAlgHomComplex12
import Proofs.MvPolynomial.MvpolyPolyMatrixLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly144
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq16
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace AuxNs5875.aux_sym_10665
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial aux_sym_4729.K aux_sym_4729.U.aux_sym_3755 Set aux_sym_7689
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_17 aux_sym_7604 complexDef_366 aux_sym_2788)
open aux_sym_3620 (Le E aux_sym_10407)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open AuxNs893 (AuxNs2430 AuxNs473)

theorem aux_lem_15761 (aux_sym_3597 : auxDef_12621) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : aux_sym_6058 R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : aux_sym_7604 R C₁) (d₂ : aux_sym_7604 R C₂) (g : ∀ i, aux_sym_7604 R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    aux_sym_7604 (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := aux_sym_1728.aux_sym_10768 aux_sym_3597 b
  have : aux_sym_2733 (aux_sym_10768 b) j 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) d₁).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) d₂).comp
  have := fun i => (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) (g i)).comp
  exact aux_sym_10488 (aux_sym_10768 b) 45
def auxDef_11804 : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : AuxStruct54) j (e : Fin j × Fin D.n ≃ Fin E.n), aux_sym_4729.U.aux_sym_4191 e → ∀ p q,
  aux_sym_4729.U.aux_sym_3452 e q ∈ aux_sym_6671.aux_sym_1032 (E.aux_sym_5807 M) {aux_sym_4729.U.aux_sym_3452 e p} → ∀ i, q i ∈ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 M) {p i}
theorem aux_sym_4128 {g r M R : ℕ} (b : aux_sym_6058 R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ E 1 R := aux_sym_10407 b (by
  have r' : ∀ {j}, Le j R r := Le.aux_decl_256 (by omega)
  have g' : ∀ {j}, Le j R g := Le.aux_decl_256 (by omega)
  refine Le.aux_sym_224 (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.aux_sym_373).mul ((Le.aux_decl_256 m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : aux_sym_10109} {g r M R m n k : ℕ}
theorem aux_sym_8675 (γ : AuxStruct114 F) (b : aux_sym_6058 R) (m : ℕ) : aux_sym_6058 (F^[m] R) := b.trans (aux_le_lem_8743 (m := 0) γ (Nat.zero_le m) R)
theorem aux_sym_212 {x : ℕ} (γ : AuxStruct114 F) (b : aux_sym_6058 R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (aux_sym_10407 (aux_sym_8675 γ b m) h).trans (aux_le_lem_461 γ (aux_sym_8675 γ b m) le_rfl)
theorem aux_sym_6198 {x : ℕ} (γ : AuxStruct114 F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (aux_sym_4136 γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem aux_sym_806 {D : AuxStruct54} (d : m ∣ n) : D.aux_sym_5807 n ≤ D.aux_sym_5807 m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem aux_sym_804 (h : AuxNs893.AuxNs34 9 g M) : AuxNs893.AuxNs34 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (aux_sym_3620.aux_le_lem_9176 (by omega) _)).trans h.2⟩
theorem aux_sym_862 (h : AuxNs893.AuxNs34 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 9 _))).trans h.2
theorem aux_sym_1950 (a : AuxStruct182) (lm : complexDef_563) (fa : auxDef_14276 F S) (h : AuxNs893.AuxNs34 9 g M) (r : ℕ) (B : AuxNs6218 g) : aux_sym_8736 B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : aux_sym_2832.AuxNs462 g r M ⊥) (ε : Fin 𝒟.n ≃ aux_sym_2832.aux_sym_3063 g r M) (f : aux_sym_4940 S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = aux_sym_2832.co M T (ε i)) ∧
      ∀ Q R, aux_sym_6058 Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → aux_sym_8460 B R → aux_sym_9622 ⟨r, ⊥, 𝒟, B⟩ R ∧ aux_sym_10149 f.aux_sym_251 (F R) := by
  have l := lm g M (aux_sym_804 h) r B _ _ _ ((S.C B.D).base M h.1 (aux_sym_862 h)).1
  obtain ⟨c, h_step_4764, aux_sym_1573⟩ := l.aux_sym_5807.2.2.1
  obtain ⟨⟨h_step_6179, aux_sym_5355⟩, -⟩ := a.b.aux_sym_4840 _ r _ c h_step_4764 aux_sym_1573
  obtain ⟨𝒟, ε, d, q⟩ := AuxNs893.aux_sym_220.aux_lem_26175 a.l.fld_1691 (a.b.aux_sym_9596 _ _ _ c h_step_4764 aux_sym_1573) aux_sym_5355
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(aux_sym_3620.aux_le_lem_7464 95 v).trans w, u.trans ((aux_sym_3620.aux_le_lem_6896 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((aux_sym_3620.up (aux_sym_4128 b u v)).trans w), fun i => (d i).trans_le (aux_sym_4729.K.P.aux_sym_105 s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable (a : AuxStruct182) (fx : aux_sym_3620.aux_sym_4831) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (aux_sym_3597 : auxDef_12621) (aux_sym_407 : auxDef_9569) (aux_sym_1298 : ringHomComplexNormDef) (aux_sym_4696 : auxDef_9620) (aux_sym_9569 : aux_sym_4729.U.aux_sym_1448) (sl : auxDef_11804) (bL : aux_sym_2832.aux_sym_604.aux_sym_4553)
  (lm : complexDef_563) (aux_sym_3843 : complexProdDef_22) (aux_sym_8248 : complexProdDef_9) (x : aux_sym_703 F S) (fa : auxDef_14276 F S) (zp : auxDef_2178 F S)
include a fx p1 aux_sym_3597 aux_sym_407 aux_sym_1298 aux_sym_4696 aux_sym_9569 sl bL lm aux_sym_3843 aux_sym_8248 x fa zp
theorem pow {B : AuxNs6218 g} (lv : AuxNs893.AuxNs34 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : aux_sym_8460 B Q) (l : j ≤ Q) : ∃ h_step_11405 h_step_34343,
    aux_sym_4191 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) (aux_sym_1043 M ⊥) (aux_sym_10315 M ⊥) j ((g + r) ^ 2 + B.E.n) h_step_11405 h_step_34343 ∧ ∀ R ≤ Q, ∀ 𝒢, AuxNs2430 R 𝒢 →
      auxDef_13222 (aux_sym_6742.aux_sym_861 j (B.X r)) (aux_sym_6742.aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) h_step_11405 (F^[30] Q)
        (AuxNs473 (aux_sym_6742.aux_sym_861 j (B.X r)) (aux_sym_6742.aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.aux_sym_8744.toAuxStruct114
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => aux_le_lem_8743 γ h Q
  have aux_sym_1323 : Q * Q + 65536 ≤ F^[1] Q := aux_sym_212 γ b 0 (((Le.aux_decl_256 le_rfl).mul (Le.aux_decl_256 le_rfl)).add Le.aux_sym_373)
  have aux_sym_1492 : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, aux_sym_4639⟩ := aux_sym_9569 B.D j
  obtain ⟨B', rfl, s'⟩ := x.aux_sym_7690 (g * j) D' (Q * Q) (by omega) (aux_sym_4639 Q s.1 l)
  obtain ⟨M', d, aux_sym_5988, v'⟩ : ∃ M', M ∣ M' ∧ AuxNs893.AuxNs34 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, aux_sym_212 γ b 2 ((Le.aux_decl_256 (v.trans (up (m := 0) (by omega)))).mul (Le.aux_decl_256 (aux_le_lem_461 (m := 1) γ le_add_self (by omega))).aux_lem_357)⟩
  obtain ⟨h, -⟩ := aux_sym_1950 a lm fa lv r B
  obtain ⟨-, aux_sym_993, ε₁, f₁, e₁, k₁⟩ := aux_sym_1950 a lm fa ⟨aux_sym_5988.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := aux_sym_1950 a lm fa aux_sym_5988 (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := aux_le_lem_461 γ (aux_sym_8675 γ b 3) le_rfl
  replace s' := aux_lem_4814 s' ((aux_le_lem_9924 (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := aux_lem_4814 s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (aux_sym_8675 γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (aux_sym_8675 γ b 3) ((aux_sym_1492.trans (le_self_add.trans aux_sym_1323)).trans (up (by omega))) v' w s'
  have L : aux_sym_4729.AuxNs34 M (F^[4] Q) := ⟨lv.1, aux_sym_862 lv, v.trans (up (m := 0) (by omega))⟩
  have L' : aux_sym_4729.AuxNs34 M' (F^[4] Q) := ⟨aux_sym_5988.1, aux_sym_862 aux_sym_5988, v'.trans (up (by omega))⟩
  have aux_sym_8537 : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.aux_sym_8744 _ _ (aux_decl_188 e i) 0 M' M _ s'.1 s.1 L' L (fun a k => aux_lem_1807 s.1.1 (by
    simp only [aux_decl_188, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => aux_lem_1807 s.1.1 (mul_zero (0 : ℝ))) (aux_eq_lem_16279 p i).1
  simp only [(aux_eq_lem_16279 p _).2] at G
  have h_step_2610 := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have aux_sym_1252 := (x.nm.nm _ M' _ s'.1 L').r
  rw [aux_sym_8537] at c₁ c₂ n₂ G h_step_2610 r2 aux_sym_1252
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' aux_sym_5988.1 d
  have aux_sym_5119 := ((aux_sym_4128 b u v).trans (aux_le_lem_461 (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have aux_sym_6258 := l.trans (up (m := 0) (n := 5) (by omega))
  have aux_sym_3081 : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have aux_sym_9404 : ∀ z ∈ aux_sym_6742.aux_sym_861 j (B.X r), aux_sym_3452 e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : aux_sym_7604 (F^[10] Q) (complexDef_366 (aux_sym_6742.aux_sym_861 j (B.X r)) (aux_sym_6742.aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) fun z => f.aux_sym_251.θ (aux_sym_3452 e z)) := by
    refine aux_sym_4729.K.P.aux_lem_13039 ((congrArg (aux_sym_7604 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (aux_lem_15761 aux_sym_3597 (aux_sym_8675 γ b 5) aux_sym_6258 aux_sym_5119 (aux_sym_3081 h_step_2610) (aux_sym_3081 (t₁.1.2.1.trans (up (by omega))))
      (aux_sym_3081 r2) (aux_sym_3081 (t₂.1.2.1.trans (up (by omega)))) (aux_sym_3081 aux_sym_1252) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (aux_sym_6198 γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, aux_sym_9404 z m, t', t1, rfl⟩, fun i => aux_sym_993.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (aux_sym_3452 e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (aux_sym_9404 z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (aux_eq_lem_9987 (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, h_step_41578⟩, X, V', V, y, t, t0, o, aux_sym_9003, aux_sym_6212⟩
    rw [funext aux_sym_6212] at h_step_41578
    obtain ⟨τ, h_step_23458, rfl⟩ := (aux_decl_167 (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) h_step_41578 (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (aux_decl_167 (a := aux_sym_993.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' h_step_6593 σ1 q using fun i => (o i).2
    have aux_sym_4166 : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((aux_lem_20215 z).symm ▸ m)
    choose β h_step_31829 hβ using fun i => show aux_sym_5591 ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (h_step_6593 i)) h_step_23458, by
        rw [mul_smul, eq_inv_smul_iff₀ (h_step_6593 i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, aux_sym_806 d g,
        _, (aux_lem_20215 _).symm, (aux_lem_20215 _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (aux_sym_4166 _ m₀.2 i) _ (aux_sym_4166 _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, aux_sym_4166 _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (h_step_31829 i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) h_step_23458, Prod.ext (funext fun c => (aux_sym_9003 c).trans ?_) (funext fun k => (aux_sym_6212 k).trans ?_)⟩
    · show _ = _ * ∏ i, aux_sym_2832.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (aux_sym_2832.aux_sym_604.aux_sym_3452 j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (aux_sym_4729.U.aux_sym_3452 e fun i a => z₀.2 (e (i, a))) k.2)
      rw [aux_lem_20215, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have aux_sym_2758 : ∀ z k, f.aux_sym_251.θ z k = aux_sym_2838 (aux_sym_2832.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have aux_sym_7073 : aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M') ((S.C B'.D).θ M')) = aux_sym_4243 f.aux_sym_251.θ :=
    (aux_sym_2832.aux_sym_604.aux_eq_lem_2414 (ε.prodCongr (.refl _)) aux_sym_2758 _).symm
  have n₁ : Fintype.card (Fin j → aux_sym_2832.aux_sym_3063 g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := aux_sym_212 γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.aux_decl_256 aux_sym_5119).mul (Le.aux_decl_256 (aux_sym_3081 h_step_2610))).pow (Le.aux_decl_256 (aux_sym_3081 aux_sym_6258)))
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  obtain ⟨h_step_53088, aux_sym_4182⟩ := aux_sym_6742.aux_lem_30084 aux_sym_1403 j
  obtain ⟨x1, aux_sym_9368⟩ := aux_sym_3843 g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (aux_sym_8248 g r j B B' e p M _ _ _ _ _ d h h').1 _ (of_complex_lem_430 i)
  replace aux_sym_9368 := fun W => aux_sym_9368 _ W (of_complex_lem_430 i)
  obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_1048 (X := aux_sym_6742.aux_sym_861 j (B.X r)) (θ := aux_sym_6742.aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) p1 i
    ((aux_sym_212 γ b 0 (Le.pow Le.aux_sym_373 (Le.aux_decl_256 lR))).trans (up (n := 10) (by omega)))
  rw [aux_sym_7073] at cl aux_sym_9368
  have aux_sym_8801 : ∀ {κ} (v : κ → ℂ), aux_sym_5591 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, aux_sym_1319, c', g2, aux_sym_8244, aux_sym_10718⟩, aux_sym_1654⟩ := aux_sym_9863 aux_sym_3597 (aux_sym_8675 γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) aux_sym_407 gp aux_sym_1298 aux_sym_4696 u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (aux_sym_9404 z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, aux_sym_8753 ▸ n, t, t0, _root_.funext fun k => (aux_sym_2758 w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (aux_sym_2758 _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (aux_sym_9404 z n.1) _ (aux_sym_9404 z n.1)).1 (aux_sym_8801 _); ⟨γ, a, δ, c, _, ⟨z, aux_sym_8753.ge n, w.symm⟩, o⟩, rfl⟩
  have h_step_15052 : A 20 (F^[10] Q) ≤ F^[13] Q := aux_sym_6198 γ 3 le_rfl
  obtain ⟨ω, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := zp _ M' aux_sym_5988 _ f _ (aux_lem_9220 t₂ ((up (n := 10) (by omega)).trans (aux_sym_4729.AuxNs924.aux_le_lem_2368 20 _))) 1
    (aux_sym_4729.K.P.aux_sym_105 ((aux_sym_8675 γ b 10).trans (aux_sym_4729.AuxNs924.aux_le_lem_2368 20 _))) 𝒢' g1 c _ _ ⟨K, aux_sym_1319, c', g2, aux_sym_8244, aux_sym_10718⟩
  have h_step_41790 : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.aux_decl_256 (aux_sym_6198 γ 4 le_rfl)
  replace aux_sym_3055 : ω ≤ F^[15] Q := le_trans (by exact_mod_cast aux_sym_3055) (aux_sym_212 γ b 14 (((h_step_41790.add h_step_41790).add (Le.aux_sym_373 (a := 2))).pow (Le.aux_decl_256 (aux_le_lem_9924 γ h_step_15052))))
  rw [aux_sym_1654] at aux_sym_9368
  have aux_sym_6682 : {W | _} ⊆ aux_sym_9054 e M '' {W | _} := fun W o => (aux_sym_9368 W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(aux_sym_2416.image _).subset aux_sym_6682, (((ncard_le_ncard aux_sym_6682 (aux_sym_2416.image _)).trans (ncard_image_le aux_sym_2416)).trans aux_sym_9490).trans (aux_sym_3055.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := aux_sym_9368 W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.aux_sym_251.κ) := Le.aux_decl_256 (n₂.trans (up (by omega)))
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := AuxNs893.A.aux_sym_1960 fx f.model o'.1 ((aux_sym_212 γ b 5 ((Le.aux_decl_256 n₂).add Le.aux_sym_373)).trans (up (n := 15) (by omega))) (AuxNs893.A.AuxNs6861.mono (aux_sym_4648 W' o').1 aux_sym_3055)
  obtain ⟨ω', dg⟩ := aux_exists_lem_512 fx aux_sym_4182 o.1
  refine AuxNs893.A.AuxNs6861.mono (aux_sym_9767 (V := {z ∈ aux_sym_6742.aux_sym_861 j (B.X r) | aux_sym_3452 e z ∈ W'}) (W := aux_sym_9054 e M W') aux_sym_3597 (aux_sym_8675 γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) aux_sym_407
    (aux_sym_4729.K.P.aux_lem_13039 (aux_lem_23869 (aux_sym_8675 γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (aux_sym_6198 γ 6 le_rfl))
    ⟨Z, fun P m => aux_lem_24547 (aux_sym_7014 P m) (aux_sym_212 γ b 15 ((Le.aux_decl_256 le_rfl).pow ((Le.pow Le.aux_sym_373 ((N.add Le.aux_sym_373).mul (N.add Le.aux_sym_373))).mul
      ((N.add Le.aux_sym_373).pow Le.aux_sym_373)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 aux_sym_619 _).trans (and_iff_right (aux_sym_9404 z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (aux_sym_8801 _)⟩, m.2⟩) (fun q m => ?_) dg) (aux_sym_6198 γ 13 (aux_sym_6198 γ 1 le_rfl))
  obtain ⟨z, m1, aux_sym_1112⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, aux_sym_1112⟩, aux_sym_4729.U.AuxNs3972.aux_sym_187 fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem aux_lem_25066 (y : AuxStruct44) (t : auxDef_6380) (l1 : finrankDef_40) (aux_sym_10871 : aux_sym_4376) : auxDef_3325 (aux_sym_17 (aux_sym_8270 F)) S := fun g r M R B lv aux_sym_8806 s δ V aux_sym_3048 => by
  have γ := x.aux_sym_8744.toAuxStruct114
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => aux_le_lem_8743 γ h R
  have v := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := aux_sym_1950 a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b aux_sym_8806.2 v (aux_le_lem_461 (m := 0) γ b le_rfl) (aux_lem_4814 s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  obtain ⟨ω, d⟩ := aux_exists_lem_512 fx aux_sym_1403 (top a t l1 h)
  replace d := AuxNs893.A.AuxNs6861.mono (aux_sym_9767 aux_sym_3597 (aux_sym_8675 γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) aux_sym_407 (aux_sym_4729.K.P.aux_lem_13039 (self aux_sym_3597 (aux_sym_8675 γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (aux_sym_6198 γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (aux_sym_6198 γ 3 (aux_sym_6198 γ 1 le_rfl))
  have aux_sym_9087 := (aux_sym_212 γ b 0 (((Le.aux_decl_256 aux_sym_8806.2).pow (Le.aux_sym_373 (a := 2))).add (Le.aux_decl_256 s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have aux_sym_6691 := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have aux_sym_8407 := aux_sym_8675 γ b (3 + (1 + 3))
  have aux_sym_3389 := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have aux_sym_7089 : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have aux_sym_1305 : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (aux_le_lem_6523 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine aux_lem_2544 (aux_sym_8235 fx _ _ _ _ 𝒯 _ β _ aux_sym_1403 (top a t l1 h) aux_sym_8407 aux_sym_6691 d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) aux_sym_1305 (aux_sym_10871 _ _ _ _ 𝒯 _ _ β _ aux_sym_1403 (aux_lem_4504 a t l1 h) (aux_lem_10918 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) aux_sym_8407 aux_sym_6691 c1 fun R' j l => ?_) δ V aux_sym_3048) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 aux_sym_3597 aux_sym_407 aux_sym_1298 aux_sym_4696 aux_sym_9569 sl bL lm aux_sym_3843 aux_sym_8248 x fa zp (Q := R' + R) lv (aux_sym_8806.2.trans le_add_self) (v.trans le_add_self)
      (aux_lem_4814 s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.aux_sym_4293, fun Y Z p aux_sym_7635 aux_sym_4725 T aux_sym_5959 aux_sym_6145 => (k.up Y Z p aux_sym_7635 aux_sym_4725 T aux_sym_5959 aux_sym_6145).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 aux_sym_9087) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have aux_sym_3409 := aux_sym_8407.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.aux_decl_256 (h.trans (aux_le_lem_8743 (m := 0) γ (Nat.zero_le m) x))
    exact aux_sym_6198 γ 1 (aux_sym_212 γ aux_sym_3409 (30 + 3) (((Le.aux_decl_256 ((γ.mono.iterate 30 (aux_sym_212 γ aux_sym_3409 2 ((Le.aux_decl_256 (aux_sym_6198 γ 1 (aux_sym_212 γ aux_sym_3409 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (aux_sym_3389.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((aux_sym_4729.AuxNs924.aux_le_lem_2368 1 x).trans (aux_sym_1305 x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have aux_sym_3409 : aux_sym_6058 (δ + R) := b.trans le_add_self
  have aux_sym_7014 := aux_sym_212 γ aux_sym_3409 7 ((Le.aux_decl_256 (le_self_add.trans (aux_le_lem_8743 (m := 0) γ (Nat.zero_le 7) _))).add (Le.aux_decl_256 aux_sym_7089))
  have aux_sym_619 := (aux_sym_212 γ aux_sym_3409 7 ((Le.aux_decl_256 aux_sym_7089).add (Le.aux_decl_256 aux_sym_7089))).trans (aux_le_lem_8743 (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ aux_sym_7014).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((aux_le_lem_8743 γ
    (n := 99 * F^[99] (δ + R)) (by unfold aux_sym_6058 at aux_sym_8407; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 aux_sym_3597 aux_sym_407 aux_sym_1298 aux_sym_4696 aux_sym_9569 sl bL lm aux_sym_3843 aux_sym_8248 x fa zp
theorem aux_sym_10830 (ch : N.aux_sym_8136) (cn : aux_sym_6671.aux_sym_10665.auxDef_10560) (lv : aux_sym_6671.F.aux_sym_3085) (base : auxDef_369) (aux_sym_1389 : auxDef_4396) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (S : aux_sym_10109) : auxDef_11804 := fun _ m0 aux_sym_9946 D _ _ _ h p q =>
  ((aux_sym_4729.U.AuxNs3972.aux_sym_10402 ch cn lv aux_sym_9946 base aux_sym_1389 dq m0 (S.C D) h).2.2.2 p q).1
end AuxNs5875.aux_sym_10665
