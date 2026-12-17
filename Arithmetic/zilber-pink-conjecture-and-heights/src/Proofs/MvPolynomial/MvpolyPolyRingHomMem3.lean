import Proofs.IntermediateField.IntermediateFieldMvpolyPoly164
import Proofs.NumberField.NumberFieldMvpolyMatrix135

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs5354
open MvPolynomial aux_sym_6671.H.AuxNs991 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54 aux_sym_9078.aux_sym_3096
open aux_sym_6671.N (aux_sym_4578 AuxStruct101)
open aux_sym_9078.F (aux_sym_138)
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem aux_lem_4302 (s) : up T E s ∈ aux_decl_700 T := by
  rcases s with s | s
  exacts [pow_mem (aux_mem_lem_689 T _) E, aux_mem_lem_689 T _]
theorem aux_lem_25174 (aux_sym_5432 : 0 < E) (s) : T s ∈ aux_decl_700 (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ aux_mem_lem_2315 aux_sym_5432 (aux_mem_lem_689 (up T E) (.inl 0)), aux_mem_lem_689 (up T E) (.inr s)]
theorem mem_of_alg_hom_lem_18 (aux_sym_5432 : 0 < E) (g : L ≃ₐ[AuxNs187 (up T E)] L) (a : L) (h : a ∈ aux_decl_700 T) : g a ∈ aux_decl_700 T :=
  mem_of_ring_hom_lem_35 (.id L) aux_lem_4302 (mem_of_ring_hom_lem_37 (g : L →+* L) (eq_of_alg_hom_lem_170 g) (mem_of_ring_hom_lem_35 (.id L) (aux_lem_25174 aux_sym_5432) h))
theorem aux_lem_14875 (aux_sym_5432 : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := aux_sym_4025 hT fun s => aux_mem_lem_2043 (aux_lem_25174 aux_sym_5432 s)
theorem aux_sym_4629 (aux_sym_5432 : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : aux_decl_700 T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[AuxNs187 (up T E)] L, ∀ b ∈ aux_decl_700 T, s (val φ b) = val φ (g b) := by
  have := (aux_lem_14875 aux_sym_5432 hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := aux_sym_6671.N.eq_of_ring_hom_alg_hom_lem_33 (mem_of_alg_hom_lem_18 aux_sym_5432) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (aux_lem_1971 (aux_lem_14875 aux_sym_5432 hT).1).aux_lem_10440 (b := k) (e ▸ aux_iff_lem_1957.1 (mem_of_ring_hom_lem_35 (.id L) (aux_lem_25174 aux_sym_5432) b.2))
    rw [← aux_sym_12 φ, ← aux_sym_12 (s.comp φ), ← e, ← hf]
    exact (aux_sym_10227 φ aux_lem_4302 f).trans (.trans (by simp only [eq_of_ring_hom_lem_129, h]) (aux_sym_10227 _ aux_lem_4302 f).symm)
  exact ⟨g, fun b hb => by rw [aux_lem_9595 φ hb, aux_lem_9595 φ (mem_of_alg_hom_lem_18 aux_sym_5432 g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure AuxStruct23 (Λ : aux_sym_899 C ζ m l Y) (c₀ : Fin (C.r 3)) (p : aux_sym_3583 D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : mvpolyOptionAevalDef_5
  hz : aux_sym_2361 C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : AuxNs1472 Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = aux_sym_9717 C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  aux_sym_9885 : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ aux_decl_700 T
variable {Λ : aux_sym_899 C ζ m l Y} {c₀ : Fin (C.r 3)} {p : aux_sym_3583 D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : AuxStruct23 Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem AuxStruct23.aux_sym_47 (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.aux_sym_8248 g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => aux_lem_9595 _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.aux_sym_9885 x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.aux_sym_9885 _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem AuxStruct23.aux_mem_lem_1360 (r) : i (t r) ∈ aux_decl_700 T := S.mon r ▸ mul_mem (pow_mem (aux_mem_lem_689 T _) _) (aux_mem_lem_689 T _)
theorem AuxStruct23.aux_mem_lem_948 {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ aux_decl_700 T := by simpa using mem_of_ring_hom_lem_35 i S.aux_mem_lem_1360 (S.tow.2.2.1 ψ h)
theorem AuxStruct23.aux_sym_5490 (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem AuxStruct23.aux_sym_7366 (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ aux_decl_700 T, ∀ y ∈ aux_decl_700 T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using mem_of_ring_hom_lem_35 (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.aux_mem_lem_1360 r) (S.tow.2.2.1 ψ b)) (S.aux_mem_lem_948 b)) _
    (mem_of_ring_hom_lem_35 i S.aux_mem_lem_1360 d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem AuxStruct23.aux_sym_4978 (aux_sym_8147 : aux_sym_6671.N.auxDef_9151) (hψ : ∀ O, aux_sym_4578 (aux_sym_1037 T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, aux_sym_138 (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : AuxNs4222 T W (ν * V x) := fun O aux_sym_5344 => by
  classical
  obtain ⟨π, hπ, o⟩ := aux_sym_5344.1
  have h_step_53953 : ∀ b ∈ aux_decl_700 T, b ∈ O := fun b h => (aux_sym_10118 _).1 (aux_iff_lem_1957.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (h_step_53953 b h)
  refine ⟨h_step_53953 _ (S.aux_sym_9885 x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (aux_mem_lem_689 T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, aux_sym_5336, aux_sym_5555, -, aux_sym_9236⟩ := aux_sym_8147 _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.aux_lem_58 hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (eq_of_alg_hom_lem_170 g) fun b h => hg b (aux_iff_lem_1957.1 h)
    obtain ⟨γ, hγ⟩ := S.aux_sym_47 (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.aux_sym_5490 κ (Sum.forall.2 ⟨fun _ => aux_sym_5336, fun _ => aux_sym_5555 _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.aux_sym_8248 (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (aux_sym_9236 _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (aux_sym_5344.2 _ (aux_iff_lem_1957.1 (natCast_mem _ _)) l).ne un
  have h_step_46250 := aux_lem_24080 (a := N) ⟨M * ν * NF, by ring⟩ u1
  have aux_sym_8166 : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O aux_sym_5344 ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.aux_sym_47 g (S.aux_sym_7366 g (fun r => by rw [S.mon]; simp [eq_of_alg_hom_lem_170]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact aux_sym_6671.N.aux_lt_lem_969 (le y b) c) (fun ψ b => hg _ (aux_iff_lem_1957.1 (S.aux_mem_lem_948 b)))
    fun ψ b => by simp [h_step_46250, aux_sym_8166 ψ b])
  obtain ⟨O', hO⟩ := aux_sym_94 (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have aux_sym_10153 : ∀ c, aux_sym_138 (C.θ 3) c₀ p c ≠ 0 → O'.valuation (aux_sym_138 (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← aux_sym_8166 ψ b, ← z, map_mul, aux_lem_24080 (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (aux_sym_151 C).model.aux_sym_4076 p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (aux_lem_24080 (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, aux_sym_1323, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (aux_sym_138 (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (aux_sym_10153 c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => aux_sym_10153 c (div_ne_zero (Finset.prod_ne_zero_iff.1 aux_sym_1492 c h) S.p0)
  have := hg _ (aux_iff_lem_1957.1 (S.aux_sym_9885 (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, aux_lem_24080 (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.aux_sym_9885 _).1, ← (S.aux_sym_9885 _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def AuxStruct23.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ aux_decl_700 T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.aux_sym_8248 z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (mem_of_alg_hom_lem_18 S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (mem_of_alg_hom_lem_18 S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [aux_sym_899.aux_sym_8248] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem AuxStruct23.aux_decl_401 (g : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (eq_of_alg_hom_lem_170 g (.inl 0))
theorem AuxStruct23.aux_decl_229 (pu : mvpolyPolyAlgHomDef_34) (hT : ∀ s, T s ∈ W) (un : ∀ x, AuxNs4222 T W (ν * V x)) (aux_sym_1326 : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (aux_sym_1037 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have aux_sym_638 : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := aux_sym_9078.aux_sym_6397.aux_eq_lem_12235 W.valuation S.e0.ne' b
    have aux_sym_6612 := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq aux_sym_6612).1 (aux_sym_9078.aux_sym_6397.aux_eq_lem_4209 W.valuation aux_sym_1326 (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one aux_sym_6612, map_div₀, r1, div_one]))
  have aux_sym_9569 : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := aux_sym_638 (by rw [← map_pow, S.aux_decl_401, map_one]) (S.aux_decl_401 z.1) (hz.1 _ (aux_mem_lem_2315 S.e0 (S.aux_decl_401 z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := aux_sym_9078.aux_sym_6091.aux_sym_5800.aux_eq_lem_4319 S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((aux_sym_9569 y hy k).trans (.trans (congrArg (· * _) (aux_sym_638
      (by rw [pow_right_comm, S.aux_decl_401, one_pow]) (by rw [pow_right_comm, S.aux_decl_401, one_pow]) h)) (aux_sym_9569 z hz s).symm)), fun r =>
      eq_of_alg_hom_lem_170 (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => aux_decl_955 Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.aux_sym_9885 _).1, ← (S.aux_sym_9885 _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := top _ _ ne
  refine aux_sym_4257 (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (aux_iff_lem_1957.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (aux_sym_1037 T)) ?_) aux_sym_1323) aux_sym_1492)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end aux_sym_6671.H.AuxNs5354
