import Proofs.Matrix.MatrixSubmoduleComplex18
import Proofs.MvPolynomial.MvpolyPolyMatrixLe27

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs5617
open Matrix aux_sym_6671.Z.AuxNs34 aux_sym_8648
open aux_sym_6671.aux_sym_2902 (aux_sym_10111 aux_sym_3653)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10662 aux_sym_324)
open aux_sym_6671.H (aux_sym_192)
open W (aux_sym_816)
open aux_sym_9078.F (aux_sym_4243)
variable {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁} {s M : ℕ} {τ : Fin s → aux_sym_5046 D₁.n ℚ} {x y : aux_sym_3583 D.n ℝ}
def aux_decl_11 (ι : aux_sym_3340 D D₁) (τ : Fin s → aux_sym_5046 D₁.n ℚ) : aux_sym_5898 D.n := (aux_decl_816 τ).comap ι.mulVecLin
theorem aux_iff_lem_1522 : y ∈ aux_sym_4713 (aux_decl_11 ι τ) ↔ ∀ j, aux_sym_192 D₁ (τ j) (aux_sym_816 ι y) = aux_sym_816 ι y := by
  rw [← aux_iff_lem_936, L.aux_lem_33201, L.aux_lem_33201]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ aux_sym_816 ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [aux_sym_816, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem aux_sym_4565 (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.AuxNs199 D₁ (τ j)) (m : x ∈ D.X) (m₁ : aux_sym_816 ι x ∈ D₁.X)
    (h : ∀ j, aux_sym_192 D₁ (τ j) (aux_sym_816 ι x) = aux_sym_816 ι x) :
    D.aux_sym_7570 (aux_decl_11 ι τ) x ∧ D.aux_sym_179 (aux_decl_11 ι τ) x = {y ∈ D.X | ∀ j, aux_sym_192 D₁ (τ j) (aux_sym_816 ι y) = aux_sym_816 ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ aux_decl_816 τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (aux_lem_17178 i m₁ h).2.1 _ a _ a', aux_iff_lem_1522.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (aux_iff_lem_1522.2 h)).trans aux_iff_lem_1522⟩
theorem aux_sym_7439 (cn : aux_sym_10665.auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) (S : aux_sym_10109) : auxDef_12606 S := by
  intro aux_sym_5344 ta re aux_sym_490 D cr
  have aux_sym_2891 : W.auxDef_194 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.aux_sym_10990.1
  obtain ⟨n, c₁, ta⟩ := ta D aux_sym_2891
  obtain ⟨c₂, r, z, aux_sym_5344⟩ := aux_sym_5344 D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (aux_sym_5344 D 1 ((aux_sym_9261 D.L ℤ).det.natAbs + 3) 3 aux_sym_2891 (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (aux_sym_1759 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.aux_decl_190 D ^ 2, fun y U B M₀ a d aux_sym_4537 m0 aux_sym_9946 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, aux_sym_10091, sz, aux_sym_3759, ht, hU, ex⟩ := ta y U B a d aux_sym_4537
  obtain rfl : U = aux_decl_11 ι τ := Submodule.ext fun v => (hU v).trans aux_lem_10803.symm
  obtain ⟨w, E, -⟩ := (aux_sym_5344 D₁ ι (X + 3) 3 s₁ (by omega) ⟨aux_sym_10091.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, aux_sym_10091.2.1, aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1,
    aux_sym_10091.2.2.2.2.1.trans (by push_cast; omega), aux_sym_10091.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, aux_sym_3336, re⟩ := re D D₁ ι X X aux_sym_2891 s₁ aux_sym_10091
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have aux_sym_7414 : 3 ∣ M := hM ▸ aux_sym_9946.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  have A := al D M _ θ 𝒯 M0 aux_sym_7414 b
  have I := fun j => aux_lem_32542 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.aux_sym_5807 M, ∃ β ∈ D₁.aux_sym_5807 3, τ j * aux_sym_5088 γ = aux_sym_5088 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := aux_sym_4255 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (aux_sym_8451 g)
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 (I j) (aux_lem_10051 g)) (aux_lem_29732 (I j))) s1 s2
    exact ⟨β, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (I j))]⟩
  obtain ⟨T, u, v⟩ := aux_eq_zero_lem_1871 I l cn c E aux_sym_7414
  have im := aux_sym_10091.2.2.2.1
  have up : ∀ β ∈ D.aux_sym_5807 M, ∃ β₁ ∈ D₁.aux_sym_5807 3, (∀ x, aux_sym_816 ι (aux_sym_47 β x) = aux_sym_47 β₁ (aux_sym_816 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.aux_sym_5807 3, ∀ x,
      aux_sym_192 D₁ (τ j) (aux_sym_47 β₁ x) = aux_sym_47 ε (aux_sym_192 D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 aux_sym_7414 β g
    refine ⟨β₁, aux_sym_10111 aux_sym_7414 p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← aux_eq_lem_7574, ← aux_eq_lem_7574]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 q).trans (L.aux_eq_lem_15563 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← aux_eq_lem_7574, ← aux_eq_lem_7574, ← aux_lem_29333, t.2, aux_lem_29333]
  have h := aux_iff_lem_1522.1 a.2.2
  have ws := (aux_sym_4565 aux_sym_10091.2.2.1 I a.1 (im y a.1) h).2
  have aux_sym_7081 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (aux_sym_816 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ aux_sym_816 ι x ∈ aux_sym_4529 τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (aux_sym_3336 x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
  rw [show aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact aux_sym_3705 g n.1)
    fun y n => aux_mem_lem_2483 ⟨n, L.aux_lem_29828⟩] at t1 t2
  replace t2 : aux_sym_9078.F.dim D.X (aux_sym_4243 θ) D.X = W.aux_decl_190 D := by rw [t2, AuxStruct54.aux_sym_5355, inf_eq_right.2 fun _ _ => L.aux_lem_29828]; rfl
  obtain ⟨-, -, -, aux_sym_6643, wd⟩ := E.pos
  refine fun k => aux_lem_11280 (aux_sym_490 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (aux_sym_10111 aux_sym_7414) _ (aux_sym_10111 aux_sym_7414) (ex M M0 aux_sym_7414) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (aux_subset_lem_152 (aux_sym_10111 ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.aux_lem_4423 a)).2,
      ⟨(A _ _ (L.aux_lem_4423 a)).1, ?_⟩, fun W ⟨aux_sym_8799, le⟩ ge => ?_⟩, aux_mem_lem_2483 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.aux_sym_722 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) (E₀.aux_sym_4243 a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (aux_sym_7081 _).2 ⟨aux_sym_3705 g n.1, im _ (aux_sym_3705 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, aux_sym_10662, aux_sym_3653]⟩
  · haveI : Countable (aux_sym_5046 D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (aux_sym_5527 D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := aux_sym_4293 aux_sym_3657 p2 b.model aux_sym_8799 ((Set.to_countable {γ : Fin s → aux_sym_5527 D₁.n | (∀ j, γ j ∈ D₁.aux_sym_5807 3) ∧
        ∃ y ∈ D.X, ∀ j, aux_sym_192 D₁ (aux_sym_5088 (γ j) * τ j) (aux_sym_816 ι y) = aux_sym_816 ι y}).image fun γ => aux_sym_1032 (D.aux_sym_5807 M)
          {y ∈ D.X | ∀ j, aux_sym_192 D₁ (aux_sym_5088 (γ j) * τ j) (aux_sym_816 ι y) = aux_sym_816 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := aux_sym_4565 aux_sym_10091.2.2.1 (fun j => aux_lem_28435 (aux_lem_10051 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.aux_lem_4423 p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (aux_sym_7081 y).1 (le n)
      choose γ g e using q
      have : ∀ j, aux_sym_192 D₁ (aux_sym_5088 (γ j)⁻¹ * τ j) (aux_sym_816 ι y) = aux_sym_816 ι y := fun j => by rw [aux_lem_29333, e, aux_eq_lem_7574, aux_sym_3653]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, aux_mem_lem_2483 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (aux_mem_lem_2483 (aux_mem_lem_725 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨aux_sym_3705 u n'.1, fun j => ?_⟩, by rw [aux_sym_10662, aux_sym_3653]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, aux_sym_192 D₁ (aux_sym_5088 (γ j) * τ j) y = y → aux_sym_47 (β₁ * γ j) (aux_sym_192 D₁ (τ j) y) = aux_sym_47 β₁ y := fun y a => by
      rw [aux_sym_10662, ← aux_eq_lem_7574 (γ j), ← aux_lem_29333, a]
    rw [q, t2, aux_eq_lem_6913 t1 (mul_mem p (g j)) (aux_sym_5080 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_step_28263 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end aux_sym_6671.aux_sym_2639.AuxNs5617
