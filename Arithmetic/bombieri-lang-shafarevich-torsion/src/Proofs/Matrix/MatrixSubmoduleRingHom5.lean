import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.Matrix.MatrixComplexEq
import Proofs.MvPolynomial.MvpolyPolyMatrix41
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module

theorem AuxNs1131.on {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 W) (z : Fin g → ℂ) : ∃ a, aux_sym_5201 W a = z := by
  obtain ⟨a, b, h⟩ := AuxNs717.aux_sym_1139 W h.2 z
  exact ⟨(a, b), h⟩

theorem AuxNs1131.aux_sym_8430 {g h C C' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (sg : aux_sym_4990 W) {ψ : aux_sym_8736 g h} {y : aux_sym_8736 h h} (p : AuxNs1704 Ω W C ψ) (q : AuxNs1704 W W C' y) :
    AuxNs1704 Ω W (C' * C) (y ∘ₗ ψ) := by
  obtain ⟨N, n1, aux_sym_6544⟩ := p
  obtain ⟨M, m1, aux_sym_1112⟩ := q
  refine ⟨M * N, fun a => by rw [← mulVec_mulVec, ← n1]; exact m1 _, fun a a' b b' i hb hb' => ?_⟩
  obtain ⟨c, hc⟩ := AuxNs1131.on sg (N *ᵥ aux_sym_5201 Ω a)
  obtain ⟨c', hc'⟩ := AuxNs1131.on sg (N *ᵥ aux_sym_5201 Ω a')
  have h1 := aux_sym_1112 c c' b b' (by rw [hc', hc, i, mulVec_smul]) (by rw [hb, hc, mulVec_mulVec]) (by rw [hb', hc', mulVec_mulVec])
  rw [Nat.cast_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (aux_sym_6544 a a' c c' i hc hc') (Nat.cast_nonneg _))

theorem AuxNs1131.aux_sym_3166 (aux_sym_7488 : auxDef_8356) (g : ℕ) (h : 0 < g) : 2 * (8 * g) ≤ ack 5 g :=
  ((AuxNs1131.aux_sym_843 g _ rfl).trans (aux_sym_7488.2.2.1 0 g (g + 16) ((Nat.add_le_add_left (by norm_num) g).trans (aux_sym_7488.2.1 0 g)))).trans (aux_sym_7488.2.2.2.2.1 (0 + 1) (by norm_num) g h)

theorem AuxNs1131.aux_sym_4779 (hul : auxDef_7185) {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {x : G → I → Q} (F : aux_decl_960 e Λ u H ϑ x) {z : Fin g → ℂ} {a : G} (h : (z, a) ∈ u) :
    ∃ U : Submodule ℂ (Fin g → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ (∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U) ∧ ∀ n : ℕ, n ≠ 0 → ∀ l ∈ Λ, n • z - l ∈ U →
      ∀ p q, AuxNs6466 (fun m : ℤ => x (m • n • a)) (p * q) → AuxNs6466 (fun m : ℤ => x (m • n • a)) p ∨ AuxNs6466 (fun m : ℤ => x (m • n • a)) q := by
  have hu := fun Γ => hul g G e Λ u F.base I H x Γ ⟨⟨ϑ, F.aux_sym_6746, F.ne, F.val⟩⟩
  obtain ⟨U, ⟨u1, aux_sym_8753⟩, aux_sym_4537⟩ := AuxNs1131.aux_sym_4537 (e := e) (ϑ := ϑ) {U | (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ l ∈ Λ, m • z - l ∈ U} (by
    obtain ⟨U, N, n0, r, t⟩ := hu ⊤
    exact ⟨U, r, N, n0, (t z a h).2 (AddSubgroup.mem_top a)⟩)
  refine ⟨U, u1, aux_sym_8753, fun n n0 l hl hw p q hpq => ?_⟩
  have aux_sym_9191 : (n • z - l, n • a) ∈ u := by
    have := u.sub_mem (u.nsmul_mem h n) ((F.base.ker.1 l).2 hl)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, sub_zero] at this
  have v1 : ∀ p ∈ AuxNs1131.AuxNs176 e ϑ U, AuxNs6466 (fun m : ℤ => x (m • n • a)) p := fun p hp m c => by
    obtain ⟨c₀, hc⟩ := F.val (m • (n • z - l)) (m • n • a) (u.zsmul_mem aux_sym_9191 m)
    exact AuxNs1131.aux_decl_16 hc (F.ne _) (AuxNs1131.complex_eval_iff_of_mvpoly_lem.1 hp _ (zsmul_mem hw m)) c
  obtain ⟨U', N, aux_sym_3759, r, t⟩ := hu (AddSubgroup.zmultiples (n • a))
  have v2 : ∀ p, AuxNs6466 (fun m : ℤ => x (m • n • a)) p → p ∈ AuxNs1131.AuxNs176 e ϑ U' := fun p hp => AuxNs1131.aux_decl_192 F.aux_sym_6746.diff r fun v aux_sym_6589 k aux_sym_5270 hk c => by
    obtain ⟨b, hb⟩ := F.base.tor v k aux_sym_5270 hk
    obtain ⟨c₀, hc⟩ := F.val v b hb
    rw [hc, smul_smul]
    exact AuxNs1131.aux_sym_9845 x _ (x b) ((t v b hb).1 aux_sym_6589) (by rintro _ ⟨m, rfl⟩; exact hp m) _
  obtain ⟨l', hl', hw'⟩ := (t (n • z) (n • a) (u.nsmul_mem h n)).2 (AddSubgroup.mem_zmultiples _)
  have le := aux_sym_4537 U' ⟨r, N * n, mul_ne_zero aux_sym_3759 n0, l', hl', by rw [mul_smul]; exact hw'⟩ fun p hp => v2 p (v1 p hp)
  exact (AuxNs1131.aux_decl_50 F.aux_sym_6746.diff (le (v2 _ hpq))).imp (v1 p) (v1 q)

theorem aux_sym_3744 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hul : aux_sym_3085.auxDef_7185) (ind : aux_sym_3085.auxDef_3543) (aux_sym_8571 : aux_sym_3085.auxDef_13442) (rat : aux_sym_3085.auxDef_4220) (aux_sym_1283 : aux_sym_3085.auxDef_3631) (fin : aux_sym_3085.auxDef_5734) (aux_sym_7045 : aux_sym_3085.auxDef_13510) (tor : aux_sym_3085.auxDef_11570) (aux_sym_8963 : aux_sym_3085.auxDef_7813) : aux_sym_3085.finrankDef_3 := by
  intro aux_sym_8265 K _ A m c s T _ x τ ρ aux_sym_8060 aux_sym_6713 ψ hψ f C hf aux_sym_10448 P
  obtain ⟨Λ, u, H, ϑ, F, aux_sym_3409, -⟩ := aux_sym_1283 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 T x τ ρ aux_sym_8060
  obtain ⟨N₁, n1⟩ := hψ.1
  obtain ⟨z₀, h₀⟩ := s.emb.base.aux_sym_1139 (up A P)
  have aux_sym_7136 : ∀ (ψ' : aux_sym_8736 A.dim (8 * A.dim)) (f' : aux_sym_3085.AuxStruct92 A →+ T) (N : Matrix _ _ ℂ), AuxNs292 s ρ ψ' f' → (∀ a, aux_sym_5201 s.W (aux_sym_152 (ψ' a)) = N *ᵥ aux_sym_5201 s.X.Ω (aux_sym_152 a)) →
      (N *ᵥ z₀, f' (up A P)) ∈ u := fun ψ' f' N i h => by
    obtain ⟨b, hb⟩ := AuxNs1131.on aux_sym_3409.sg (N *ᵥ z₀)
    rw [← hb]
    exact (aux_sym_3409.aux_sym_8744 b _).2 (i N h z₀ _ b h₀ hb)
  obtain ⟨U, u1, ⟨k, aux_sym_5270, l, hl, hk⟩, aux_sym_4779⟩ := AuxNs1131.aux_sym_4779 hul F (aux_sym_7136 ψ f N₁ hf n1)
  have aux_sym_8615 : aux_sym_5201 s.W '' aux_sym_5109 (8 * A.dim) = Λ := Set.ext fun z => ⟨by rintro ⟨b, hb, rfl⟩; exact (aux_sym_3409.aux_sym_5846 b).2 hb, fun h => by
    obtain ⟨b, rfl⟩ := AuxNs1131.on aux_sym_3409.sg z
    exact ⟨b, (aux_sym_3409.aux_sym_5846 b).1 h, rfl⟩⟩
  obtain ⟨n, C', y, N, n0, nb, aux_sym_4960, h_step_38291, aux_sym_6884, aux_sym_5336, aux_sym_5555⟩ := aux_sym_7045 _ s.e s.W s.κ s.ε s.θ s.aux_sym_5355 s.k s.fd.1
    (fun γ M M0 => (s.law γ M M0).imp fun _ h => ⟨h.1, h.2.1, trivial⟩) U (by rw [aux_sym_8615]; exact u1)
  have aux_sym_6417 : N *ᵥ l ∈ Λ := by
    obtain ⟨b, rfl⟩ := AuxNs1131.on aux_sym_3409.sg l
    have hb := (aux_sym_3409.aux_sym_5846 b).1 hl
    obtain ⟨a, rfl⟩ := aux_sym_2950.T.aux_eq_lem_1763 (x := b) one_ne_zero (by rw [one_smul]; exact hb)
    rw [← aux_sym_6884]
    exact (aux_sym_3409.aux_sym_5846 _).2 (aux_sym_2950.T.aux_iff_lem_2033.2 (h_step_38291 a (aux_sym_2950.T.aux_iff_lem_2033.1 hb)))
  have e2 : ∀ a, aux_sym_5201 s.W (aux_sym_152 ((y ∘ₗ ψ) a)) = (N * N₁) *ᵥ aux_sym_5201 s.X.Ω (aux_sym_152 a) := fun a => by rw [← mulVec_mulVec, ← n1]; exact aux_sym_6884 _
  have h2 : y ∘ₗ ψ ∈ s.Hom := ⟨⟨_, e2⟩, fun a h => h_step_38291 _ (hψ.2 a h)⟩
  obtain ⟨G, hG⟩ := ind K A m c s T x τ ρ aux_sym_8060
  obtain ⟨f', i'⟩ : ∃ f', AuxNs292 s ρ (y ∘ₗ ψ) f' := ⟨_, (hG _ h2).1⟩
  have a' := aux_sym_7136 _ f' _ i' e2
  rw [← mulVec_mulVec] at a'
  generalize N₁ *ᵥ z₀ = z at a' hk aux_sym_4779
  have aux_sym_6762 : IsOfFinAddOrder (f' (up A P)) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Nat.pos_of_ne_zero aux_sym_5270, F.base.ker.2 _ (by
    have q := aux_sym_5336 _ hk
    rw [mulVec_sub, mulVec_smul] at q
    have := u.sub_mem (u.nsmul_mem a' k) ((F.base.ker.1 _).2 aux_sym_6417)
    rwa [Prod.smul_mk, Prod.mk_sub_mk, q, sub_zero] at this)⟩
  have g1 := Nat.pos_of_ne_zero aux_sym_6713
  have hB := tor aux_sym_8265 _ T _ s.k _ _ x _ _ (aux_sym_8571 K A m c s T x τ ρ aux_sym_8060 aux_sym_6713) ((fin _ _ T s.e Λ u H ϑ x F).1 _ (AuxNs1131.aux_sym_3166 aux_sym_7488 _ g1))
  have ho := AuxNs1131.aux_sym_61 (S := {a | aux_sym_9773 s.k (x a) ∧ IsOfFinAddOrder a}) (a := f' (up A P)) (fun j => ⟨by
    rw [← map_nsmul, ← map_nsmul]
    exact (rat K A m c s T x τ ρ aux_sym_8060 _ h2 f' _ i' (AuxNs1131.aux_sym_8430 aux_sym_3409.sg aux_sym_10448 aux_sym_4960) _).1, aux_sym_6762.nsmul⟩) hB
  have aux_sym_543 := Nat.mul_pos aux_sym_6762.addOrderOf_pos n0
  have h_step_24744 := u.nsmul_mem a' (addOrderOf (f' (up A P)))
  rw [Prod.smul_mk, addOrderOf_nsmul_eq_zero] at h_step_24744
  refine ⟨_, aux_sym_543, AuxNs1131.aux_sym_373 finrank_pos s.fd.2 ho nb (ack_le_ack (by norm_num : 7 ≤ 8) le_rfl) ((aux_sym_8963 _).1 g1).1, aux_sym_4779 _ aux_sym_543.ne' _ ((F.base.ker.1 _).1 h_step_24744) ?_⟩
  rw [mul_smul, ← smul_sub, ← neg_sub]
  exact nsmul_mem (neg_mem (aux_sym_5555 z)) _
end aux_sym_3085.P
