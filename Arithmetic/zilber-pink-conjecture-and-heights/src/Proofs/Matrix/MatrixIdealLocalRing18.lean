import Proofs.Matrix.MatrixIdealLocalRing3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Padic.PadicMatrixDet10
import Proofs.Matrix.MatrixDetLocalRing
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3591
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K aux_sym_4504.X AuxNs4163 IsLocalRing
open AuxNs3383 (aux_iff_lem_1207 aux_lem_21491 aux_lem_28225 aux_lem_28918 aux_lem_30639 aux_sym_7422 aux_lem_21191 of_ring_hom_lem_100 aux_sym_7081)
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open aux_sym_5566 (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
theorem aux_sym_3214.aux_lem_26822 (κ : aux_sym_3214 e) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) {F t S α L} {a : aux_sym_9729 e L} {ξ y E} {ε : aux_sym_4702 e} (f : aux_sym_9612 e F) (ht : t ∈ T e.H ⊤)
    (al : AuxNs6498.AuxNs5559 D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.aux_sym_7508 ξ y E) (b : AuxNs120 e.H.L ε) (u : aux_sym_4323 e ε * E * aux_decl_38 α = t * aux_sym_4323 e F) : ringHomSubringDef e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.subring_complex_eq_lem aux_sym_3546 e (B.aux_iff_lem_91.1 (B.mem_of_norm_lem_14 κ.aux_lem_226 aux_sym_9735 aux_sym_3150 (aux_mem_lem_2260 h) (q := ⟨⟨3, Nat.prime_three⟩, κ.aux_lem_226.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← aux_eq_lem_7028]
      exact of_prime_lem_86 e.aux_sym_7617.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.aux_sym_1252 (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.aux_sym_9570 _ a ha _ _ E o
  have : aux_sym_4323 e ε * g₁ = t * g₀⁻¹ := aux_decl_336 o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (aux_sym_1904 (κ.aux_lem_162.aux_lem_22736 m₀).1)]
    rfl)
  refine κ.aux_sym_2825 (κ.aux_decl_367 b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (aux_sym_4323 e ε) (aux_sym_1904 (κ.aux_lem_162.aux_lem_22736 m₁).1), this]
  exact mul_mem (mul_mem (aux_sym_5566.aux_lem_7219 ht) (aux_lem_26682 κ.aux_lem_162 m₀)) (aux_lem_26682 κ.aux_lem_162 m₁)
def auxDef_12749 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {X : Prop} {S : aux_sym_2723} (_ : X = AuxNs3010 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) S) (e : aux_sym_6649 D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : aux_sym_9729 e (3 * M)} {φ : a.R →+* a.R} {U J : aux_sym_1547 e} {S : aux_sym_5898 D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : aux_sym_5046 e.s.N ℂ}
  {y : aux_sym_3583 D.n ℝ} {E : AuxStruct153 e} {P : aux_sym_4702 e}
namespace aux_sym_3214
variable (κ : aux_sym_3214 e)
include κ
theorem ring_hom_eq_of_coprime_lem (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) (el : aux_sym_8539) (eps : ringHomSumDef) (aux_sym_4847 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (nb : auxDef_12749 (rfl : ringHomDef_182 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (f : aux_sym_9612 e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : aux_sym_9152 e (t₀ * aux_sym_4323 e F)) (aux_sym_3979 : M.Coprime p) (ha : a ∈ e.𝒜 _) (aux_sym_4565 : AuxNs6498.Lift a φ) (rk : AuxNs6498.finrankDef_2 D.y₀ e.𝔱 S)
    (hy : y ∈ D.aux_sym_179 S D.y₀) {x₀} (o : a.aux_sym_7508 (e.ι.comp x₀) y E) (hP : AuxNs3051 e a e.ringHomDef_149 x₀ P) (aux_sym_6520 : AuxNs6441 e.H e.μ P) (k : ℕ) :
    ∃ (U J : aux_sym_1547 e) (I : aux_sym_10610 a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.aux_sym_4509, aux_decl_886 I ϖ x ∧ aux_sym_2733 a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ aux_sym_8139 I S (t₀ * aux_sym_4323 e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := aux_sym_8840 κ.aux_sym_7314 e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, aux_sym_1186⟩ := nb M aux_sym_3979 a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.aux_sym_5994.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, h_step_19516, -, -, un⟩ := (aux_sym_4847 p _ _ U₀ w).2.2.2.2.1 (aux_decl_814 e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.aux_sym_5994.2 (eq_of_ring_hom_lem_158 y₁ ▸ AuxNs3383.aux_lem_9209 w.1 κ.aux_sym_5994 κ.aux_decl_287 (aux_sym_10933.aux_lem_7800 e ha aux_sym_4565) (κ.aux_lem_26778 ha κ.aux_sym_5994 κ.aux_sym_3329 hP aux_sym_4565)
    (aux_lem_23276 (aux_sym_9586 e.toAuxStruct242) κ.aux_sym_5994.1 (κ.aux_lem_24327 ha κ.aux_sym_5994 κ.aux_sym_3329 hP) aux_sym_6520))
  have pull : ∀ {U V : aux_sym_1547 e} {x π}, aux_sym_2733 a U x → aux_sym_10576 U V π → aux_sym_2733 a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.aux_sym_4775 z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.aux_sym_4509 := (hm.aux_sym_4775 y₀).symm.trans s₁
  obtain ⟨-, aux_sym_9054, aux_sym_7758⟩ := aux_sym_1186 U _ n₁
  obtain ⟨J, I, ϖ, aux_sym_7758⟩ := aux_sym_7758 φ k aux_sym_4565 (eq_of_ring_hom_lem_158 π₁ ▸ h_step_19516 :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ aux_sym_9054 aux_sym_7758 ⊢
  have aux_sym_9982 := aux_sym_7758.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := aux_lem_12 w aux_sym_4847 aux_sym_7858 el aux_sym_7758.hm.1 aux_sym_7758.hm.2.2.1 (𝒪 := aux_sym_8139 I S (t₀ * aux_sym_4323 e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, aux_sym_4731, o', aux_sym_10895⟩ := aux_sym_9054 S (.inr rk) y₀ s₀ y hy E b o (aux_lem_4324 w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := r.2 M aux_sym_3979 a ha α _ E' (aux_lem_13321 al) o'
    obtain ⟨z₁, s, rfl⟩ := AuxNs3383.eq_of_ring_hom_lem_148 el eps (κ.aux_sym_7314.2 p e.toLoc).2.2.1 w aux_sym_4847 (fun v => ((κ.aux_sym_7314.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.aux_sym_4537 _ _).2) aux_sym_4731 fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := eq_of_ring_hom_lem_255 f1
    obtain ⟨P₁, h₁⟩ := κ.exists_of_ring_hom_lem_8 ha κ.aux_sym_5994 κ.aux_sym_3329 (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := aux_sym_7758.un _ _ z₁ P₁ _ ε₁ κ.aux_sym_5994 κ.aux_sym_3329 (κ.aux_lem_26778 ha κ.aux_sym_5994 κ.aux_sym_3329 h₁ aux_sym_4565) (κ.aux_lem_26822 aux_sym_9735 aux_sym_3150 aux_sym_3546 f ht₀ al ha o' f2 aux_sym_9157) aux_sym_2616
      aux_lem_21191 (aux_sym_3991 _ h₁)
    exact κ.aux_sym_115 aux_sym_10895 (v z₂ ⟨(aux_sym_7758.hm.1.aux_sym_4775 z₂).symm.trans s, α, E', ε₁, al, aux_sym_9982 ▸ o', aux_sym_9157, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, aux_sym_7758, aux_sym_9982 ▸ pull n₁ aux_sym_7758.hm.1, aux_sym_9982 ▸ rfl, cl⟩
variable {I : aux_sym_10610 a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.aux_sym_4509)
include sz
end aux_sym_3214
theorem aux_lem_25514 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aut : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) (el : aux_sym_8539) (eps : ringHomSumDef) (aux_sym_4847 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (aux_sym_5134 : ringHomDef_80)
    (nb : ringHomDef_182) (aux_sym_2003 : subringComplexDef_13) (aux_sym_7435 : subringComplexDef) (aux_sym_5213 : auxDef_5784) : auxDef_11257 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( ((aux_lem_8802 k aut).aux_decl_400 ((aux_exists_lem_541 aux_sym_5134).aux_decl_400 (AuxNs3010.aux_decl_400 nb (AuxNs3010.aux_decl_400 aux_sym_2003 (AuxNs3010.aux_decl_400 aux_sym_7435 aux_sym_5213))))).mono
    fun {D _ p _} e 𝔥 k E₀ aux_sym_5270 r i wi h_step_50595 => by
  obtain ⟨κ, ⟨_, aux_sym_5134⟩, nb, aux_sym_2003, aux_sym_7435, aux_sym_5213⟩ := 𝔥
  replace aux_sym_5213 := (aux_sym_5213 k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, aux_sym_3081, sr, ⟨j, fj, aux_sym_2324⟩, hθ⟩ := aux_sym_2003 F f i wi h_step_50595
  have w := aux_sym_8840 κ.aux_sym_7314 e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : aux_sym_5046 e.s.N (ZMod (p ^ 1)) → aux_sym_5046 D.n ℚ → Prop := fun x θ => ∃ t ∈ aux_sym_10331 e, AuxStruct26 D p θ ∧ aux_sym_4323 e F * aux_decl_38 θ = aux_sym_4323 e (t * F) ∧ aux_sym_7783 p 1 t (aux_sym_7081 _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.aux_sym_179 S D.y₀, aux_sym_79 θ x = x) ∧ ∀ α, AuxNs6498.AuxNs5559 D e.r 3 S α → Commute α θ
  choose! ϑ aux_sym_4395 using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, aux_sym_3979, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.aux_sym_9828.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := aux_sym_4395 x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.aux_sym_9570 _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * aux_sym_4323 e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (aux_sym_1904 (κ.aux_lem_162.aux_lem_22736 m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, h_step_45904, h_step_12782, e₃, h⟩ := aux_sym_7435 M aux_sym_3979 a ha θ' y E l ξ _ (mul_mem hg (aux_lem_26682 κ.aux_lem_162 m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, aux_sym_4565⟩ := aux_sym_10933.aux_exists_lem_184 e ha
  have ok := aux_sym_10933.aux_lem_7800 e ha aux_sym_4565
  obtain ⟨P, hP⟩ := κ.exists_of_ring_hom_lem_8 ha κ.aux_sym_5994 κ.aux_sym_3329 x₀
  obtain ⟨u, aux_sym_1524, aux_sym_1945, du⟩ := h P hP
  have aux_sym_6520 := aux_lem_16016 h_step_45904.1.1 h_step_12782 (aux_sym_3805 (aux_lem_29681 _) (AuxNs3383.aux_lem_9930 aux_sym_1524)) aux_sym_1945
  have aux_sym_9583 := κ.aux_lem_26778 ha κ.aux_sym_5994 κ.aux_sym_3329 hP aux_sym_4565
  obtain ⟨U, J, I, ϖ, x, z, sz, aux_sym_7758, aux_sym_8643, rfl, cl⟩ := κ.ring_hom_eq_of_coprime_lem aux_sym_9735 aux_sym_3150 aux_sym_3546 el eps aux_sym_4847 aux_sym_7858 nb f ht₀ r aux_sym_3979 ha aux_sym_4565 rk hy o hP aux_sym_6520 k
  have aux_sym_2016 := AuxNs3383.of_ring_hom_lem_234 w.1 κ.aux_sym_5994 κ.aux_decl_287 ok I aux_sym_9583 ((((aux_sym_5134 _ _ _ ok _ rfl _ J w κ.aux_sym_3329).2 k I).2 _ _ z P κ.aux_sym_5994 κ.aux_sym_3329 aux_sym_9583).1 aux_sym_6520)
  clear aux_sym_5134 nb aux_sym_2003 aux_sym_7435 h
  obtain ⟨ω, Γ, h_step_2564, h_step_32531, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := eq_of_ring_hom_lem_296 (hΓ _ _ _ o sr.2.1 h_step_2564)
  replace h_step_32531 := (of_ring_hom_lem_48 h_step_32531 (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ h_step_32531
  have e₄ : ε * c' = diagonal l * ε := aux_lem_22595 (aux_decl_336 o (by
    rw [aux_sym_561, aux_sym_561, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (aux_sym_4323 e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, aux_eq_lem_7437 ht₁, Matrix.mul_assoc]))
  have h_step_2014 := aux_sym_1904 h_step_45904.1.1
  have aux_sym_7403 : AuxNs120 e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) h_step_2014, ← e₄]; exact aux_lem_27455 (aux_lem_27455 h_step_45904.1 h_step_32531) (aux_lem_16206 h_step_45904.1)
  have δ := (κ.aux_sym_5889 (.id _)).2
  have h_step_23398 := κ.aux_decl_367 h_step_45904.1 (h_step_45904.2 ℂ (aux_sym_7980 e))
  have ge := κ.aux_decl_367 (aux_lem_16091 I.fr.1.1 z) (I.fr.1.2 ℂ ((aux_sym_7980 e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ h_step_2014]
  obtain ⟨h, aux_sym_442, c₄⟩ := κ.aux_sym_472 sz aux_sym_7758 aux_sym_9583 aux_sym_2016 (mul_mem (aux_lem_26682 κ.aux_sym_10449 h_step_23398) (mul_mem (aux_sym_5566.aux_lem_7219 (tor δ aux_sym_7403 aux_lem_27819)) h_step_23398))
    (aux_sym_3805 (aux_lem_100 h_step_12782 h_step_2014) (aux_sym_3805 (aux_lem_29681 l) h_step_12782)) (aux_lem_2262 (aux_lem_2262 aux_sym_1945 (by
      rw [AuxNs4985, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, aux_sym_2935, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (aux_lem_28022 (mul_nonsing_inv _ h_step_2014) aux_sym_1945))
  refine ⟨h, aux_sym_5213 M aux_sym_3979 a ha J φ I aux_sym_4565 aux_sym_8643 z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, aux_lem_13321 al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h aux_sym_442 sr.1 sr.2.1 o hΓ c₄, π, aux_sym_3081, fun ν v aux_sym_6806 aux_sym_8367 => ?_,
    κ.aux_sym_317 (mul_mem ge (aux_lem_26682 κ.aux_sym_10449 h_step_23398)) aux_sym_7403.1 fj aux_sym_2324
      (aux_lem_28918 (aux_lem_21491 (by simp only [mul_assoc, mul_nonsing_inv _ h_step_2014, mul_one])) (aux_sym_7422 ε⁻¹ (aux_lem_8300 aux_sym_5270 c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, aux_sym_6438⟩ := hθ ν v aux_sym_6806 aux_sym_8367
  obtain ⟨n, hn⟩ := AuxNs3383.aux_sym_6944 (k := 1) (f := s) w.1 κ.aux_sym_5994 κ.aux_sym_3329 (aux_sym_9586 e.toAuxStruct242) w.2.2.1.isPrime aux_lem_21191 aux_lem_21191 (let ⟨_, z⟩ := aux_sym_5566.aux_eq_lem_6182 hs.1; z ▸ aux_lem_29681 _) (by
    obtain ⟨_, z⟩ := aux_sym_5566.aux_eq_lem_6182 hs.1
    rw [AuxNs4985, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, aux_sym_6438⟩
  obtain ⟨t, ht, -, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := aux_sym_4395 n ex
  obtain ⟨c, h₁, h₂⟩ := κ.aux_decl_25 sz aux_sym_5270 ht₀ cl ht aux_sym_6691 aux_sym_7089 aux_sym_4226 hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ h_step_32531 c₄
  have h₅ : c * c' = c' * c := aux_lem_22595 (aux_decl_336 o (by
    rw [aux_sym_561, aux_sym_561, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← aux_eq_lem_12289, aux_sym_9087.eq, aux_eq_lem_12289, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := aux_iff_lem_1207.1 (aux_lem_28918 (aux_lem_28225 a3) (aux_lem_28918 hn (aux_lem_28225 aux_sym_5404)))
  have h₇ := aux_iff_lem_1207.1 (aux_lem_8300 aux_sym_5270 c₄)
  replace h₂ := aux_iff_lem_1207.1 h₂
  rw [aux_iff_lem_1207, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.aux_sym_10449.aux_lem_22736 ge).1.map _).mul (h_step_32531.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul]))
end aux_sym_6671.aux_sym_6390.AuxNs3591
