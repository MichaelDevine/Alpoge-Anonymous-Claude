import Proofs.NumberField.NumberFieldMvpolyMatrix127
import Proofs.MvPolynomial.MvpolyPolyIdealLe7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs5354
section
open MvPolynomial aux_sym_6671.H.AuxNs991 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54 aux_sym_9078.aux_sym_3096
open aux_sym_9078.F (aux_sym_138)
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : aux_sym_899 C ζ m l Y} {I : AuxStruct7 C m'} {p : aux_sym_3583 D.n ℝ} {Ψ h_step_15726 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem AuxStruct23.aux_sym_4537 (S : AuxStruct23 Λ I.c₀ p Ψ t N e M ν a i J T u V) (aux_sym_6922 : auxDef_5028) (aux_sym_939 : auxDef_3080) (pu : mvpolyPolyAlgHomDef_34) (aux_sym_8147 : aux_sym_6671.N.auxDef_9151)
    {x} {k : AuxStruct297} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : aux_sym_6738 I ζ x fun i => y i)
    (aux_sym_1814 : AuxNs1671.aux_sym_7490 C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (aux_sym_10865 : ∀ i, (y i : ℂ) ∈ O)
    (aux_sym_9748 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (h_step_36118 : O.valuation π < 1)
    (aux_sym_4537 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (aux_sym_6534 : O.valuation (y I.z) = O.valuation π ^ j) (aux_sym_6083 : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, aux_sym_138 (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (aux_sym_8753 : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (aux_sym_10939 : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (aux_sym_1037 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : aux_sym_9917 Λ F) (ev : aux_decl_700 ξ →+* ℂ) (gt : G.aux_sym_2406 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ aux_decl_700 ξ)
    (φ : aux_decl_700 T →+* F) (g : Λ.G) (aux_sym_1305 : ∀ x, φ x ∈ aux_decl_700 ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (aux_sym_2616 : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (aux_sym_9157 : ∀ x, val φ (ν * V x) = ν * Λ.aux_sym_8248 g (G.U false) x) : ∃ s : Finset (aux_decl_700 ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.aux_sym_8248 g (G.U false) a) → aux_sym_1951 Λ (aux_sym_3555 l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have h_step_46250 := aux_lem_24080 (dvd_mul_right _ _) aux_sym_10939
  have h_step_5294 := nz (aux_lem_24080 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have aux_sym_3336 : j ≠ 0 := by rintro rfl; exact aux_sym_6083 (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : aux_decl_700 T →+* ℂ, ∀ b ∈ aux_decl_700 T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ aux_sym_1305), fun b h => by
    rw [aux_lem_9595 _ h, aux_lem_9595 φ h, aux_lem_9595 ev (aux_sym_1305 _)]; rfl⟩
  have aux_sym_2538 : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : aux_decl_700 T, q b ∈ O := fun O h b => by
    rw [← aux_sym_12, hq _ b.2, aux_sym_12]
    exact aux_iff_lem_131.1 (mem_of_ring_hom_lem_23 ev (aux_mem_lem_689 ξ) (aux_sym_1305 b) (aux_sym_1305 b)) O fun i => hy i ▸ h i
  have aux_sym_4055 : ∀ b : aux_decl_700 T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((aux_sym_10118 (algebraMap ℚ ℂ)).2 fun O h => aux_sym_2538 O (fun i =>
    (aux_sym_10118 (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have aux_sym_1323 : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (aux_mem_lem_689 T _), ← hy, ← f1, aux_lem_9595 φ (aux_mem_lem_689 T _), aux_lem_531 ev (aux_sym_1305 _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← aux_sym_1323, h, zero_pow S.e0.ne'])
  have aux_sym_4257 : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.aux_mem_lem_948 h), aux_sym_2616 ψ h, aux_lem_585 ev (natCast_mem _ _) (aux_mem_lem_689 ξ _), aux_eq_lem_4, hy]
  have h_step_46092 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [aux_lem_585 ev (natCast_mem _ _) (mU z), aux_eq_lem_4, gt]
  have aux_sym_9620 : ∀ z, val q (ν * V z) = ν * Λ.aux_sym_8248 g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.aux_sym_9885 z).2, aux_sym_9157]; exact h_step_46092 _
  obtain ⟨W, hW⟩ := aux_sym_94 (aux_decl_700 T).subtype Subtype.val_injective q O (aux_sym_2538 O aux_sym_10865)
  have lt : ∀ b ∈ aux_decl_700 T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => aux_lem_9595 q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (aux_eq_lem_4 q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨aux_sym_2538 O aux_sym_10865 b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, aux_sym_1323, aux_sym_6534]; exact pow_lt_one₀ zero_le' h_step_36118 aux_sym_3336)) aux_sym_10939 fun ψ h => ⟨(aux_sym_9748 ψ h).1, by
        rw [aux_sym_4257 ψ h, map_mul, h_step_46250, one_mul, (aux_sym_9748 ψ h).2, ← aux_sym_1323, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.aux_decl_229 (y := y) (z := z) pu (fun r => (hW ⟨_, aux_mem_lem_689 T r⟩).1)
    (S.aux_sym_4978 aux_sym_8147 (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un aux_sym_8753) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.aux_sym_7366 ι (S.aux_sym_5490 ι (eq_of_alg_hom_lem_170 ι)) (val q · = 0) (fun b c d f h => by rw [aux_lem_585 q c f, h, zero_mul])
      (fun ψ b => (aux_lem_432 q (mem_of_alg_hom_lem_18 S.e0 ι _ (S.aux_mem_lem_948 b)) (S.aux_mem_lem_948 b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [aux_lem_585 q (natCast_mem _ _) (S.aux_mem_lem_948 b), aux_eq_lem_4, aux_sym_4257 ψ b]
        exact mul_ne_zero (nz h_step_46250) (mul_ne_zero (nz h_step_46250) (O.valuation.ne_zero_iff.1
          ((aux_sym_9748 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have aux_sym_5829 : ∀ (ι : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.aux_sym_8248 γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.aux_sym_8248 (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => aux_decl_955 Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ h_step_5294 ((aux_sym_9620 (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, aux_sym_7098⟩ := aux_sym_939 k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow aux_sym_3336] at aux_sym_6534; exact z0 (O.valuation.zero_iff.1 aux_sym_6534)) h_step_36118 aux_sym_4537 aux_sym_6534 aux_sym_6083 aux_sym_8753 aux_sym_1323
  obtain ⟨ι₀, h₀⟩ := aux_sym_4629 S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (aux_lem_4302 r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.aux_sym_47 (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.aux_mem_lem_948 b)).symm.trans (by
    rw [aux_sym_4257 ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have h_step_22281 : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := aux_sym_6922 D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 h_step_22281 fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.aux_sym_7594 σ _ _ w h_step_22281 mk
  have e₀ := aux_sym_5829 ι₀ γ₀ h a₀ fun z => (h₀ _ (S.aux_sym_9885 z).2).symm.trans (by
    rw [aux_sym_9620, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (mem_of_alg_hom_lem_18 S.e0 ι₀ b c) c)).2 (by
    rw [aux_lem_432 q (mem_of_alg_hom_lem_18 S.e0 ι₀ b c) c, ← h₀ b c, aux_lem_9595 q c]; exact s1 _ (aux_sym_4055 _) (aux_sym_2538 O aux_sym_10865 _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, aux_sym_1951 Λ (aux_sym_3555 l v) (g * z.2 * g⁻¹) := fun z hz => by
    have aux_sym_5495 := fun ι => aux_mem_lem_2315 (T := T) S.e0 (S.aux_decl_401 ι ▸ one_mem _)
    have one := ((aux_lem_531 q (aux_sym_5495 z.1) _).symm.trans (congrArg _ (S.aux_decl_401 z.1))).trans (aux_lem_319 q)
    obtain ⟨c, hc⟩ := aux_sym_7098 (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← aux_lem_585 q (aux_sym_5495 ι₀) (aux_mem_lem_689 T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (aux_mem_lem_689 T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (aux_sym_5495 _) _) (pow_mem (aux_sym_5495 _) _))).2 (by
      rw [aux_lem_432 q (pow_mem (aux_sym_5495 _) _) (pow_mem (aux_sym_5495 _) _), aux_lem_531 q (aux_sym_5495 _), aux_lem_531 q (aux_sym_5495 _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (aux_lem_23163 (aux_sym_1814 σ w mk l lp.pos)).pow_left c⟩
  have := (aux_lem_14875 S.e0 S.bas).isAlgebraic_field
  have := aux_sym_6671.N.aux_sym_2496 (K := AuxNs187 (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨alg_hom_lem_107 (K := AuxNs187 (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.aux_sym_8248 γ V z) ∧ ¬ aux_sym_1951 Λ (aux_sym_3555 l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.aux_sym_8248 γ V z) ∧ ¬ aux_sym_1951 Λ (aux_sym_3555 l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : aux_decl_700 T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => aux_sym_6671.N.aux_sym_904 b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, aux_sym_1305 b⟩, fun τ γ b c d => by_contra fun aux_sym_8494 => ?_⟩
  obtain ⟨ι, hι⟩ := aux_sym_4629 S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ aux_decl_700 T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.aux_sym_47 (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (mem_of_alg_hom_lem_18 S.e0 ι _ (S.aux_mem_lem_948 h)), hq _ (S.aux_mem_lem_948 h), hι _ (S.aux_mem_lem_948 h), aux_sym_2616 ψ h, map_mul, map_natCast, b])
  have e' := aux_sym_5829 ι γ' γ a' fun z => by
    rw [hq _ (mem_of_alg_hom_lem_18 S.e0 ι _ (S.aux_sym_9885 z).2), hι _ (S.aux_sym_9885 z).2, aux_sym_9157, map_mul, map_natCast, aux_sym_899.aux_sym_8248, d]; exact h_step_46092 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ aux_sym_8494⟩)
  have aux_sym_7331 := mem_of_alg_hom_lem_18 S.e0 ι _ z.2
  refine f ((lt _ (sub_mem aux_sym_7331 z.2)).2 ?_)
  rw [hq _ (sub_mem aux_sym_7331 z.2), aux_lem_432 φ aux_sym_7331 z.2, hι _ z.2, aux_sym_12]
  exact c _ (Finset.mem_image_of_mem _ hz)
end
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H.AuxNs6496 aux_sym_6671.H.AuxNs991 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800
open aux_sym_9078.F (aux_sym_138)

theorem aux_sym_5049 {k : AuxStruct297} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem] at this
  simpa using this

open Classical in
theorem _root_.AuxNs1671.R.aux_sym_10752 (aux_sym_6922 : auxDef_5028) (hm : mvpolyOptionAevalDef_5) (free : auxDef_595) (aux_sym_939 : auxDef_3080) (pu : mvpolyPolyAlgHomDef_34) (aux_sym_8147 : aux_sym_6671.N.auxDef_9151) : AuxNs1671.R.AuxNs488 := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp aux_sym_3759 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_step_15726
  intro hb
  have h0 : Ψ ⊆ h_step_15726 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ aux_decl_700 t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := aux_lem_12302 (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, h_step_50167⟩ := IsNoetherian.noetherian (RingHom.ker (aux_sym_1037 (Subtype.val : h_step_15726 → K)))
  choose sz aux_sym_2965 using exists_of_mvpoly_lem_3 (τ := h_step_15726)
  obtain ⟨aux_sym_10146, fr⟩ := free D C ζ hz m₀
  have x1 := (aux_sym_787.aux_sym_5800.const e).mul aux_sym_787.aux_sym_5800.aux_decl_6
  have aux_sym_9368 := x1.mul aux_sym_787.aux_sym_5800.aux_decl_6
  have aux_sym_2778 := (aux_sym_9368.add aux_sym_787.aux_sym_5800.aux_decl_6).add (aux_sym_787.aux_sym_5800.const (c1 + N * M + 1))
  have aux_sym_7014 := ((aux_lem_21423 (aux_lem_21423 aux_sym_2778)).add (aux_sym_787.aux_sym_5800.const 1)).add (aux_lem_27992 2 ((aux_lem_27992 (Fintype.card (Fin (C.r 3)))
    ((aux_sym_787.aux_sym_5800.const (n ^ n)).mul aux_sym_2778)).mul aux_sym_2778))
  have aux_sym_9616 := (aux_sym_787.aux_sym_5800.const m₀).mul aux_sym_787.aux_sym_5800.aux_decl_6
  obtain ⟨aux_sym_10046, h4⟩ := (((aux_sym_787.aux_sym_5800.const (N * M)).add (aux_lem_27992 aux_sym_10146 aux_sym_787.aux_sym_5800.aux_decl_6)).add (x1.add (aux_sym_9368.mul aux_sym_9368))).add
    ((aux_sym_9616.mul aux_sym_9616).mul (((aux_sym_7014.mul aux_sym_7014).mul (aux_sym_7014.mul aux_sym_7014)).add ((aux_sym_7014.add (aux_sym_787.aux_sym_5800.const 1)).mul aux_sym_7014)))
  refine ⟨aux_sym_10046 + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc aux_sym_6792 z0 r1 r2 aux_sym_1252 hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl aux_sym_10151 => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, aux_sym_5952, mon, tr⟩ := aux_sym_7565 ht j fun r => e * Nat.card Λ.G * a (t r)
  have aux_sym_2850 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ aux_sym_2850
  have ju : ∀ o, J (i (b o) / M) = aux_sym_9717 C ζ I.c₀ p o := fun o => by
    rw [map_div₀, aux_sym_5952, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := eval_eq_zero_of_ring_hom_complex_lem Λ hp p0 J fun c => ju (some c)
  have aux_sym_3776 : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have aux_sym_4936 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e aux_sym_3776) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, aux_sym_8663, aux_sym_1726⟩ := alg_hom_finset_eq_zero_lem hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (aux_lem_9130 hq' (by omega)) (aux_lem_9130 hq (by omega)) (mul_pos aux_sym_3759 M0) (aux_lem_19769 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((aux_sym_4240.aux_sym_353 _).pow _).mul (aux_sym_4240.aux_sym_353 _)).mono (by have := aux_sym_4936 (ha _ (tow.2.1 r)).le; omega) (by simpa using aux_le_lem_8195 _),
        mul_mem (pow_mem (aux_sym_2301 T _) _) (aux_sym_2301 T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show aux_sym_1037 (fun r => i (t r)) = i.comp (aux_sym_1037 t) from RingHom.ext fun f => (aeval_eq_of_ring_hom_lem_2 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 aux_sym_8663 aux_sym_1726
  generalize aux_sym_5944 : aux_sym_638 (aux_sym_638 Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at aux_sym_1726
  have S : AuxStruct23 Λ I.c₀ p Ψ t N e M ((N * M) ^ aux_sym_638 Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (aux_sym_1726 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (aux_sym_1037 T) (((N * M) ^ aux_sym_638 Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (aux_sym_1726 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := mvpoly_poly_eq_zero_lem_7 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos aux_sym_3759 M0) _).ne')
      (sub_ne_zero.2 h)) (aux_lem_22566 this.1 (by omega)) ((card_le_of_alg_hom_finset_lem_2 hT this.2).trans (by omega))
    exact ⟨N', aux_sym_6438, aux_sym_6135, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 aux_sym_6544 using key
  obtain ⟨NF, aux_sym_1305, f1, f2⟩ := fr l Y Λ aux_sym_10151
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos aux_sym_3759 M0) aux_sym_1305) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    aux_lem_19769 (aux_le_lem_10267 (aux_le_lem_10267 (aux_le_lem_10267 Nat.lt_two_pow_self.le (aux_lem_19769 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) aux_sym_10146)))
      (aux_le_lem_10267 (aux_lem_19769 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e aux_sym_3776)) (aux_le_lem_963 (aux_sym_4936 le_rfl))))
      (aux_lem_19769 (card_prod_le_lem_8 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v aux_sym_1814 => ⟨0, fun h_step_47882 O h _ nd hO => ?_⟩⟩
  obtain ⟨aux_sym_2416, aux_sym_9490, π, j', aux_sym_3336, aux_sym_4410, aux_sym_4648, h_step_39768, aux_sym_2875⟩ := hQ h_step_47882 h
  rw [← hO] at aux_sym_2416 aux_sym_9490 aux_sym_4648 h_step_39768 aux_sym_2875
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy aux_sym_10448
  replace aux_sym_10448 : ∀ f, AuxNs30 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    aux_sym_10448 f a ((aeval_eq_of_ring_hom_lem_2 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := aux_sym_5049 hO nd
  have aux_sym_692 := aux_lem_24080 (dvd_mul_right _ _) u
  have ub := aux_lem_24080 (dvd_mul_right _ _) aux_sym_692
  have aux_sym_10152 := aux_lem_24080 (dvd_mul_left _ _) aux_sym_692
  have aux_sym_1904 := aux_lem_24080 (dvd_mul_right _ _) ub
  have aux_sym_7014 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have aux_sym_9569 : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow] at h; exact h
  have aux_sym_5336 : ∀ f : MvPolynomial h_step_15726 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (aux_sym_1037 fun ψ : h_step_15726 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (aux_sym_10448 (rename (fun ψ : h_step_15726 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : h_step_15726 => s ψ) t f ▸ aux_sym_2248 (aux_sym_2965 f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (h_step_50167.le (Ideal.subset_span hf))))))
      (h_step_50167.ge hf))
  have aux_sym_5555 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using aux_sym_10448 _ (aux_sym_2248 (aux_lem_26662 (aux_sym_2248 (aux_sym_10128 (s (b o))) (Nat.le_add_left 1 M)) (aux_lem_8308
        (mvpoly_lem_190 (n := M) Nat.lt_two_pow_self.le) (aux_sym_10128 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have aux_sym_3657 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using aux_sym_10448 _ ((((aux_sym_4958.X (s (t r))).mono (by omega) le_rfl).aux_sym_60 ((((aux_sym_4958.X I.z).pow (a (t r))).mul
        (aux_sym_4958.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using aux_le_lem_115 (a := 1) (b := P) (by omega))) (by simp [aux_sym_1252])
  have aux_sym_9236 : ∀ z, V z ∈ aux_decl_700 fun o => i (b o) / M := fun z => mem_of_ring_hom_lem_35 (.id L)
    (fun c => aux_mem_lem_689 (fun o => i (b o) / M) (some c)) (aux_iff_lem_1957.2 ⟨q', hq'.1, (hV z).2⟩)
  have aux_sym_4183 : ξ I.z ≠ 0 := fun h => aux_sym_7014 ((hy _).symm.trans (by rw [h, aux_sym_290]))
  obtain ⟨φ, g, aux_sym_6713, g1, g2, aux_sym_8244, aux_sym_10718⟩ := S.aux_sym_283 tr h0 (fun o => ⟨(hb o).1, hu o⟩) aux_sym_9236 G ok aux_sym_4183 aux_sym_5336 aux_sym_5555 aux_sym_3657
  obtain ⟨q'', V', hq'', hV'⟩ := eval_eq_zero_of_ring_hom_complex_lem Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.aux_sym_4537 aux_sym_6922 aux_sym_939 pu aux_sym_8147 loc aux_sym_1814 lp aux_sym_7014 aux_sym_2416 (fun ψ h => ⟨(aux_sym_9490 ψ h).1.le, aux_sym_9569 (aux_sym_9490 ψ h).2⟩) ((aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O _ _).1 aux_sym_4648)
    (fun z h c => (aux_sym_9078.aux_sym_6397.comap_lem_5 O _ _ _).1 (h_step_39768 ⟨z, h⟩ ((aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem_22 O _ _).2 c))) (aux_sym_9569 aux_sym_2875)
    (Nat.not_dvd_of_pos_of_lt aux_sym_3336 (by omega)) (fun O => f2 p hp _ O p0) ?_ (aux_lem_24080 (dvd_mul_right _ _) aux_sym_10152) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g aux_sym_6713 g1 g2 aux_sym_8244 aux_sym_10718
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, aux_sym_1904, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, aux_lem_24080 (dvd_mul_right _ _) aux_sym_1904, aux_lem_24080 (dvd_mul_left _ _) aux_sym_10152, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := aux_sym_6544 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ aux_lem_24080 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact mem_of_ring_hom_lem_35 (.id F) (fun c => aux_mem_lem_689 ξ _) (aux_iff_lem_1957.2 ⟨q'', hq''.1, (hV' z).2⟩)

end aux_sym_6671.H.AuxNs5354
