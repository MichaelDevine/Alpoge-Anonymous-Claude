import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141
import Proofs.IntermediateField.IntermediateFieldMatrixIdealMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open MvPowerSeries aux_sym_6671.aux_sym_4702
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

theorem aux_sym_4978 {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module B M] (f : A →+* B) (a : B)
    (h : ((algebraMap B (Localization.Away a)).comp f).FormallyUnramified) (δ : B →+ M)
    (l : ∀ x y, δ (x * y) = x • δ y + y • δ x) (z : ∀ x, δ (f x) = 0) (b : B) : ∃ N : ℕ, a ^ N • δ b = 0 := by
  let := f.toAlgebra
  let := Module.compHom M f
  have : IsScalarTower A B M := ⟨fun x y m => mul_smul (f x) y m⟩
  have : Algebra.FormallyUnramified A (Localization.Away a) := RingHom.formallyUnramified_algebraMap.1 (by
    rw [IsScalarTower.algebraMap_eq A B]; exact h)
  let D : Derivation A B M := .mk' { δ with map_smul' := fun x y => (l (f x) y).trans (by rw [z, smul_zero, add_zero]; rfl) } l
  obtain ⟨⟨_, N, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
    (KaehlerDifferential.map A A B (Localization.Away a))).1 (Subsingleton.elim
      (KaehlerDifferential.map A A B (Localization.Away a) (KaehlerDifferential.D A B b)) 0)
  have := congrArg D.liftKaehlerDifferential (show a ^ N • KaehlerDifferential.D A B b = 0 from e)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at this
  exact ⟨N, this⟩

theorem eq_zero_of_localization_subring_lem {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] {S S' : Subring B} (le : S ≤ S') (a : S)
    (h : (Localization.awayMap (Subring.inclusion le) a).Etale) (δ : B →+ M) (l : ∀ x y, δ (x * y) = x • δ y + y • δ x)
    (z : ∀ ⦃x⦄, x ∈ S → δ x = 0) {b : B} (hb : b ∈ S') : ∃ N : ℕ, a.1 ^ N • δ b = 0 :=
  aux_sym_4978 (Subring.inclusion le) (Subring.inclusion le a) (by
    have := RingHom.FormallyUnramified.stableUnderComposition (algebraMap S _) _
      (RingHom.formallyUnramified_algebraMap.2 inferInstance) h.formallyUnramified
    rwa [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp] at this)
    (δ.comp S'.subtype.toAddMonoidHom) (fun a b => l a b) (fun a => z a.2) ⟨b, hb⟩

def aux_decl_907 {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (δ : B →+ M) (l : ∀ x y, δ (x * y) = x • δ y + y • δ x) :
    Subring B := { δ.ker with
  mul_mem' := fun {a b} (x : δ a = 0) (y : δ b = 0) => show δ _ = 0 by rw [l, x, y, smul_zero, smul_zero, add_zero]
  one_mem' := by simpa using l 1 1 }

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : aux_sym_6119 m}
theorem alg_hom_complex_eq_lem {σ : Type} (a : aux_sym_4014) : algebraMap aux_sym_4014 (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem aux_mem_lem_31 (G : AuxStruct77 m V p) (I : aux_sym_6119 m) : m.J I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ => m.aux_le_lem_2611 (h.2.gen.1 I)
theorem aux_mem_lem_1971 (G : AuxStruct77 m V p) (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) : aux_sym_260 m c I ∈ m.A V ⊤ :=
  mul_mem (m.aux_mem_lem_1651 V c) (mul_mem (m.aux_mem_lem_1810 V _) (aux_mem_lem_31 G I))

theorem aux_decl_227 : aux_sym_7338 := by
  intro T m V p G c hc I M _
  have hm := aux_mem_lem_1971 G c I
  obtain ⟨-, K, π, s, -, g⟩ := G
  refine (and_iff_right_of_imp fun H => ?_).2 fun δ l z f h e => aux_sym_4978 _ h (g.aux_sym_4369 ⊤ le_top c hc I h (m.aux_sym_1813 V)
    (fun b => ⟨_, m.aux_mem_lem_1810 V (I b)⟩) e fun _ => rfl).formallyUnramified δ l (fun P => ?_) f
  · intro _ δ l aux_sym_7014 aux_sym_619 f
    choose N hN using fun i => @H (Module.compHom M (m.A V ⊤).subtype) (δ.comp (m.A V ⊤).subtype.toAddMonoidHom) (fun a b => l a b) (by
      rintro ⟨_, _⟩ (⟨a, -, rfl⟩ | ⟨b, rfl⟩)
      exacts [aux_sym_7014 a, aux_sym_619 b]) ⟨_, m.aux_mem_lem_1810 V i⟩ ⟨_, hm⟩ rfl
    let δ' := (DistribSMul.toAddMonoidHom M (aux_sym_260 m c I ^ ∑ i, N i)).comp δ
    have l' : ∀ x y, δ' (x * y) = x • δ' y + y • δ' x := fun x y => by simp [δ', l, smul_comm x, smul_comm y]
    have k : m.A ⊤ ⊤ ≤ aux_decl_907 δ' l' := m.aux_sym_4136 (fun a _ => show aux_sym_260 m c I ^ (∑ i, N i) • δ (algebraMap aux_sym_4014 T.R a) = 0 by
      rw [aux_sym_7014, smul_zero]) fun i => by
      obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      change aux_sym_260 m c I ^ (∑ i, N i) • δ (m.z i) = 0
      rw [e, pow_add, mul_smul, show aux_sym_260 m c I ^ N i • δ (m.z i) = 0 from hN i, smul_zero]
    obtain ⟨A, a1, a2⟩ := m.aux_lem_22754 fun _ : Unit => f
    obtain ⟨le, aux_sym_4369⟩ := a1.aux_lem_32148
    obtain ⟨n, e⟩ := eq_zero_of_localization_subring_lem le ⟨_, m.aux_mem_lem_1651 ⊤ c⟩ (aux_sym_4369 c hc _ rfl).1 δ' l' k (aux_sym_6412.aux_sym_5613 (a2 ()))
    refine ⟨n + ∑ i, N i, ?_⟩
    rw [pow_add, mul_smul, show aux_sym_260 m c I ^ n = (m.z (I 0) * m.J I) ^ n * m.aux_sym_176 c ^ n by rw [aux_sym_260, mul_pow, mul_comm], mul_smul]
    exact smul_eq_zero_of_right _ e
  · change _ ∈ aux_decl_907 δ l
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]; exact z _ (.inl a.2)
    | add P Q a b => rw [map_add]; exact add_mem a b
    | mul_X P i a => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact mul_mem a (z _ (.inr ⟨i, rfl⟩))

theorem aux_sym_828 {σ S : Type} [CommRing S] (W : AddSubgroup S) (F G : MvPowerSeries σ S) {a : σ →₀ ℕ} (a0 : a ≠ 0)
    (h : ∀ b < a, ∀ c < a, coeff b F * coeff c G ∈ W) :
    coeff a (F * G) - constantCoeff F * coeff a G - constantCoeff G * coeff a F ∈ W := by
  classical
  rw [coeff_mul, ← Finset.sum_sdiff (s₁ := {(0, a), (a, 0)}) (by simp [Finset.insert_subset_iff]), Finset.sum_pair (by simp [a0]),
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, mul_comm (coeff a F), sub_sub, add_sub_cancel_right]
  refine sum_mem fun ⟨b, c⟩ e => ?_
  simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at e
  obtain ⟨rfl, e1, e2⟩ := e
  exact h b (lt_add_of_pos_right b (pos_iff_ne_zero.2 fun z => e2 (by simp [z]))) c
    (lt_add_of_pos_left c (pos_iff_ne_zero.2 fun z => e1 (by simp [z])))

theorem aux_sym_6015 (G : AuxStruct77 m V p) (hc : c ∈ m.χ) {x : T.X} (h : T.ev x (aux_sym_260 m c I) ≠ 0) {σ : Type}
    (τ τ' : T.R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f) (a' : ∀ f, constantCoeff (τ' f) = T.ev x f)
    (e : ∀ b, τ (m.z (I b)) = τ' (m.z (I b))) (f : T.R) : τ f = τ' f := by
  let := Module.compHom ℂ (T.ev x : T.R →+* ℂ)
  suffices ∀ μ f, coeff μ (τ f - τ' f) = 0 from sub_eq_zero.1 (MvPowerSeries.ext fun μ => this μ f)
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    have z : ∀ f, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, a', sub_self]
    obtain rfl | aux_sym_3731 := eq_or_ne μ 0
    · exact z
    intro f
    obtain ⟨N, q⟩ := (aux_decl_227 T m V p G c hc I ℂ).1 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
      rw [map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
        have aux_sym_8407 := aux_sym_828 ⊥ (τ f) (τ g - τ' g) aux_sym_3731 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
        have aux_sym_6691 := aux_sym_828 ⊥ (τ' g) (τ f - τ' f) aux_sym_3731 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
        rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at aux_sym_8407 aux_sym_6691
        change coeff μ (τ (f * g) - τ' (f * g)) = T.ev x f * coeff μ (τ g - τ' g) + T.ev x g * coeff μ (τ f - τ' f)
        rw [← a, ← a', ← aux_sym_8407, ← aux_sym_6691, ← map_add, map_mul, map_mul]
        exact congrArg _ (by ring)) (fun b => by simp) (fun b => by simp [e]) f
    exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)

theorem aux_sym_60 : auxDef_6731 := by
  intro T m V p G c hc x I τ h t r σ a f
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by simp [a]
  have s := hasSubst_of_constantCoeff_zero z
  have k : ∀ y : ℂ, substAlgHom s (C y) = C y := (substAlgHom s).commutes
  rw [← coe_substAlgHom s]
  refine aux_sym_6015 G hc h σ (((substAlgHom s).restrictScalars aux_sym_4014).comp τ) a (fun f => ?_) (fun b => ?_) f
  · change constantCoeff (substAlgHom s (τ f)) = _
    rw [← sub_add_cancel (τ f) (C (T.ev x f)), map_add, map_add, k, coe_substAlgHom,
      constantCoeff_subst_eq_zero s z (by simp [t.1]), zero_add, constantCoeff_C]
  · change _ = substAlgHom s (τ _)
    rw [t.2, map_add, k, substAlgHom_X, add_sub_cancel]

end aux_sym_6671.AuxNs64.P
