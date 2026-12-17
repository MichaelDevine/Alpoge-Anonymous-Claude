import Proofs.Matrix.MatrixIdealRingHom14
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixIdealRingHom23
import Proofs.General.AuxLemmas1569
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.Matrix.MatrixIdealRingHom6
import Proofs.Matrix.MatrixCoprime
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_7508
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172 aux_sym_3395)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : AuxStruct54} {𝒞 : D.AuxNs171} {α α' β β' : aux_sym_5046 D.n ℚ} {e : aux_sym_6649 D 𝒞 p} {E E' Z Z' : AuxStruct153 e}
  {y : aux_sym_3583 D.n ℝ} {b : aux_sym_9729 e (3 * M)} {b' : aux_sym_9729 e (3 * M')} {n n' : aux_sym_4702 e} {x : ℂ}
section
variable (h3 : 3 < p) (up : AuxNs6498.AuxStruct134 e.𝒜)
include h3 up
end
def auxDef_7323 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 11)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => (∀ N α y β β' α', AuxStruct77 e N α y → AuxStruct26 D p β → AuxStruct26 D p β' → α' * β = β' * α →
    aux_sym_10430 D D (p ^ (2 * N)) α' → AuxNs6498.Eqv p 3 α' 1 → AuxStruct77 e N α' (aux_sym_79 β y)) ∧
  ∀ N α β y, AuxStruct77 e N α (aux_sym_79 β y) → AuxStruct26 D p β → ∃ β' α₀, AuxStruct26 D p β' ∧ β' * α₀ = α * β ∧ AuxStruct77 e N α₀ y
theorem aux_lem_10866 (aux_sym_7758 : auxDef_3472) (gp : coprimeDef_27) : auxDef_7323 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 aux_sym_7758 <| aux_lem_13796 gp <| of_prime_lem_150 fun D C p _ e _ h3 _ gp _ aux_sym_7758 => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.aux_sym_2926 _ _ _ k.choose_spec.2 (aux_mem_lem_1068 g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.fld_1150.cover 1 _ c i
    obtain ⟨a', m', aux_sym_444, E', o'⟩ := e.fld_1150.cover 1 _ c (e.aux_sym_2926 _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := aux_sym_7758 N α y β β' α' g k k' q h 1 c a m a' m' ξ aux_sym_444 E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (aux_mem_lem_1068 g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (aux_mem_lem_2260 (aux_lem_5129 h b))
  have k' : AuxStruct26 D p β' := ⟨d, c, b'⟩
  rw [aux_eq_lem_13502 b', ← aux_eq_lem_7517] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (aux_lem_4445 k) (aux_lem_4445 k') (by rw [mul_assoc, mul_assoc, aux_eq_lem_8832 b, mul_one])
    (aux_lem_12350 e.w (aux_lem_5129 (aux_lem_33225 b') (aux_lem_5129 h b)) u (by
      rw [aux_eq_lem_12289, aux_eq_lem_12289, ← mul_smul_comm, ← smul_mul_assoc]
      exact (aux_lem_27311 _ (aux_lem_4445 k')).mul ((complex_lem_184 _ h).mul (aux_lem_27311 _ k))) (by
      rw [inv_eq_right_inv (aux_sym_5566.aux_sym_10.aux_eq_lem_16063 (aux_eq_lem_14076 b') (aux_sym_5566.aux_sym_10.aux_eq_lem_16063 (aux_eq_lem_8832 h) (aux_eq_lem_8832 b))), aux_eq_lem_12289, aux_eq_lem_12289, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((aux_lem_27311 _ (aux_lem_4445 k)).mul (complex_lem_184 _ (aux_lem_33225 h))).mul (aux_lem_27311 _ k'))) (aux_lem_19064 three_pos (by rw [aux_eq_lem_7028]; exact u.2.1))
  rw [← aux_lem_12298, aux_eq_lem_14076 b, aux_lem_7875] at this
  exact ⟨β', _, k', by rw [← mul_assoc, aux_eq_lem_8832 b', one_mul], this⟩)
def auxDef_10906 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 25)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ N E₀, aux_sym_9152 e E₀ → ∀ n ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N,
  ∃ α, AuxStruct77 e N α D.y₀ ∧ aux_sym_2857 α (aux_sym_4323 e n * E₀) (p ^ (2 * N))
theorem aux_lem_22670 (w : auxDef_6781) (aux_sym_4847 : auxDef_12116) (aux_sym_3549 : ringHomDef_30) (cn : ringHomDef_80) (nb : ringHomDef_182) (aux_sym_6690 : auxDef_3143) (ge : auxDef_6879) (aux_sym_4243 : ringHomDef_26) (tr : auxDef_7323) : auxDef_10906 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 aux_sym_3549 <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 cn)) <| aux_lem_13796 nb <| aux_lem_13796 aux_sym_6690 <| aux_lem_13796 ge <| aux_lem_13796 aux_sym_4243 <| aux_lem_13796 tr <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 aux_sym_3525)) <|
    of_prime_lem_150 fun D C p _ e _ h3 _ K _ tr _ aux_sym_4243 _ ge _ aux_sym_6690 _ nb _ cn _ aux_sym_3549 N E₀ aux_sym_638 n hn => by
  have c := Nat.coprime_one_left p
  have W := aux_sym_8840 w e.toLoc
  obtain ⟨-, aux_sym_9569, -, h_step_45741, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874.2
  obtain ⟨a₀, m₀, h_step_30717, F, h_step_41578⟩ := e.fld_1150.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (aux_sym_3549 _ a₀ m₀).1
  have t := (aux_lem_7875 D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.fld_1150.can _ a₀ m₀ φ₀ h_step_30717 _ F l₀ h_step_41578 (e.fld_1150.hs _ a₀ m₀ φ₀ 1 1 h_step_30717 F l₀ c aux_lem_5485 (t ▸ h_step_41578))
  have ok := ((aux_sym_3549 _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := aux_sym_638.2 1 c a m 1 ξ F' aux_lem_1492 (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, aux_sym_6544⟩, aux_sym_1186⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := aux_sym_6544 e.W (.id _) x₀ aux_sym_9569.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (aux_sym_1186 U x n1).2.2 φ (4 * N + 1) l (eq_of_ring_hom_lem_158 x ▸ (aux_lem_23276 (aux_sym_8164 e.toAuxStruct242) a.aux_sym_6746 ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : aux_sym_1547 e} {𝒪}, V.aux_sym_10647 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have aux_sym_10535 : ∀ {A : Type} [CommRing A], (aux_sym_6695 p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (aux_sym_4847 p _ _ J W).2.2.2.1 fun k => aux_sym_10535 W.2.2.1.isPrime (map_one y ▸ of_ring_hom_lem_150 y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := aux_sym_158 W aux_sym_4847 aux_sym_9569.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.ringHomDef_149 U W h_step_45741).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, aux_sym_7635, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', h_step_36973, s1, s2, fa⟩, aux_sym_3558⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [aux_sym_7635, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, aux_sym_7167, aux_sym_4350, -⟩ := pl V₀ I₀ V π' s1
  rw [← aux_sym_7167, ← aux_sym_4350] at fa
  obtain ⟨z, s, β, E, ε, h_step_21579, v, rfl, cp⟩ := pt (aux_sym_6690 _ E₀ aux_sym_638 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.ringHomDef_149.mapMatrix⟩) (aux_sym_10535 aux_sym_3558)
  obtain ⟨α, y, -, t⟩ := (aux_sym_4243 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (aux_eq_lem_11743 s)
  obtain ⟨γ, -, t⟩ := aux_mem_lem_1823 (fun _ => aux_lem_12701 h_step_36973) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, aux_sym_1573⟩ := tr.2 N _ β _
    ⟨aux_lem_14134 dvd_rfl h_step_36973 t, 1, c, a, m, a', m', V, _, x', _, fa.aux_decl_314 (aux_lem_4726 t2), z, s, aux_lem_23012 (aux_lem_4726 t2) t⟩ h_step_21579
  refine ⟨α₀, aux_sym_1573, β', k', 1, c, a', m', _, E', by rwa [r, aux_lem_12298], ?_⟩
  obtain ⟨n', -, a1⟩ := aux_eq_lem_3496 (K _ e.W (aux_sym_1945 e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := aux_eq_lem_4702 aux_sym_9569 a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = aux_sym_4323 e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, aux_sym_9219 h3 dvd_rfl v₁ v, mul_assoc, aux_sym_561, Matrix.mul_assoc] at q
  rw [r, aux_eq_lem_12289 _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_4323 e n), ← aux_sym_561, a2, aux_sym_561 k,
    Matrix.mul_assoc (aux_sym_4323 e k)]
  exact ((of_matrix_complex_lem_11 u).symm.trans (of_matrix_complex_lem_11 (s2.1.map z.mapMatrix))).mul _)
theorem aux_lem_25007 (w : auxDef_6781) (aux_sym_8265 : finsetDef_333) (aux_sym_638 : auxDef_7714) (aux_sym_8744 : auxDef_11567) (up : auxDef_12269) (tr : auxDef_7323) (aux_sym_6786 : auxDef_10906) : auxDef_13155 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 (aux_lem_19660 aux_sym_8265) <| aux_lem_13796 aux_sym_638 <| aux_lem_13796 aux_sym_8744 <| aux_lem_13796 up <| aux_lem_13796 tr <| aux_lem_13796 aux_sym_6786 <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 aux_sym_3525)) <|
    of_prime_lem_150 fun D C p _ e _ h3 _ K _ aux_sym_6786 _ tr _ up _ aux_sym_8744 _ ⟨E₀, aux_sym_638⟩ _ aux_sym_8265 N β h_step_21579 => by
  obtain ⟨-, aux_sym_9569, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := aux_sym_8265 N
  choose! A A1 A2 using aux_sym_6786 N E₀ aux_sym_638
  obtain ⟨F, t, ht, f, rfl⟩ := aux_sym_638.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := aux_sym_5566.aux_sym_10.aux_lem_10361 ht
  have aux_sym_2891 : ∀ n ∈ s, ∀ n' ∈ s, aux_sym_3505 e.w.V (aux_sym_4323 e n * (t * aux_sym_4323 e F)) (aux_sym_4323 e n' * (t * aux_sym_4323 e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (aux_sym_4323 e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (aux_sym_4323 e S), aux_sym_98 hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := aux_eq_lem_3496 (K _ e.W (aux_sym_1945 e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := aux_eq_lem_3496 (K _ e.W (aux_sym_1945 e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, aux_eq_lem_10521 b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have aux_sym_2767 : ∀ {x Z}, x ∈ AuxNs420 p e.H e.μ e.ringHomDef_149 N → aux_sym_3505 e.w.V (aux_sym_4323 e x * aux_sym_4323 e F) Z → ∃ n : s, aux_sym_3505 e.w.V (aux_sym_4323 e n.1 * aux_sym_4323 e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [aux_sym_561, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (of_matrix_complex_lem_11 u).trans r⟩
  have B : ∀ α, AuxStruct77 e N α D.y₀ → ∃ n : s, aux_sym_3505 e.w.V (aux_sym_4323 e n.1 * aux_sym_4323 e F) ((p : ℂ) ^ (2 * N) • (aux_sym_4323 e F * aux_decl_38 α)) := fun α g => by
    obtain ⟨-, h1, j, aux_sym_3336, h2⟩ := aux_sym_8744 N α g
    obtain ⟨Γ, a, b, r⟩ := aux_decl_367 hS f aux_sym_9569 (K _ _ (aux_sym_1945 e.w _)).2 (aux_mem_lem_1068 g).1 h1 aux_sym_3336 h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, aux_sym_561, Matrix.mul_assoc] at r
    exact aux_sym_2767 c ((of_matrix_complex_lem_11 u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have aux_sym_9412 : ∀ {d α} (n : s), aux_sym_10430 D D d α → auxDef_12172 e.w D α → aux_sym_4055 p α ∈ aux_sym_8795 D p 3 →
      aux_sym_3505 e.w.V (aux_sym_4323 e (φ n).1 * aux_sym_4323 e F) ((p : ℂ) ^ (2 * N) • (aux_sym_4323 e F * aux_decl_38 α)) → ∃ γ ∈ D.aux_sym_5807 3, α = aux_sym_5088 γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (aux_mem_lem_1068 g).1 h (aux_sym_8744 N _ g).1 o (aux_mem_lem_1068 g).2.2 k (.aux_decl_336 (aux_decl_421 _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := aux_sym_9412 n (aux_mem_lem_1068 g).1 (aux_sym_8744 N _ g).1 (aux_mem_lem_1068 g).2.2 (q ▸ hφ n')
    exact Subtype.ext (aux_sym_2891 _ n.2 _ n'.2 ((A2 n (sl n.2)).aux_sym_1952 h3 up (.aux_decl_157 (aux_lem_26507 m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ aux_sym_444 E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩
    have h_step_42282 := aux_lem_9974 f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := aux_sym_2767 (x := r * aux_sym_2809 p e.H e.μ N ν e.W) ⟨ν, r, ⟨aux_sym_5566.aux_lem_7219 hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := aux_eq_lem_5265 hr.1
      exact commute_diagonal _ _⟩ .aux_sym_169
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := aux_sym_9412 n (aux_lem_5129 aux_sym_6212 h_step_42282.1) (aux_lem_21280 h_step_42282.1 q h_step_42282.2) (aux_eq_lem_7517 τ _ ▸ aux_lem_15787 (aux_mem_lem_856 aux_sym_6212 aux_sym_9003.2.2.1) (N.rec
      (by rw [pow_zero, aux_eq_lem_7028]; exact aux_mem_lem_2615) fun N ih => by
        rw [pow_succ, aux_eq_lem_7517]; exact aux_lem_15787 ih (aux_mem_lem_856 e.aux_sym_9828.aux_sym_7902.1.choose_spec e.aux_sym_9828.aux_sym_7902.2.2.1))) (by rwa [z, aux_sym_561 _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (aux_lem_27235 ⟨d, cd, hb'⟩ (aux_lem_26507 m)) (by rw [aux_sym_2799, i, mul_assoc]) k v
  have T : ∀ {α M} {b : aux_sym_9729 e (3 * M)} {ξ E}, AuxStruct77 e N α (AuxNs6498.aux_sym_79 β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.aux_sym_7508 ξ (AuxNs6498.aux_sym_79 α (AuxNs6498.aux_sym_79 β D.y₀)) E →
      ∃ n ∈ s, ∃ β', AuxStruct26 D p β' ∧ β' * A n = α * β ∧ aux_sym_3505 e.w.V (aux_sym_4323 e n * (t * aux_sym_4323 e F)) ((p : ℂ) ^ (2 * N) • (E * aux_decl_38 α * aux_decl_38 β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g h_step_21579
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := aux_sym_9412 n (aux_mem_lem_1068 g).1 (aux_sym_8744 N _ g).1 (aux_mem_lem_1068 g).2.2 a
      rw [← mul_assoc] at r
      have k := aux_lem_27235 k' (aux_lem_26507 l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).aux_sym_1952 h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, aux_lem_12298], by
        rw [r, aux_eq_lem_12289, Matrix.mul_assoc]; exact .aux_sym_169⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := aux_sym_2891 n a n' a' ((s₁.trans (((of_ring_hom_lem_118 (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (aux_mem_lem_1068 g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← aux_sym_5566.aux_sym_10.aux_eq_lem_16063 (aux_eq_lem_8832 h) (aux_eq_lem_8832 h_step_21579.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      aux_eq_lem_14076 k₁.choose_spec.2, mul_one, r₂, mul_assoc α', aux_eq_lem_8832 h_step_21579.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := aux_lem_27235 k₂ (aux_lem_4445 k₁)
  obtain ⟨γ, l, y⟩ := aux_lem_24660 i cd three_pos (aux_sym_10146 h3) (by rw [z, aux_eq_lem_7517, ← aux_eq_lem_13502 h]; exact aux_lem_15787 (aux_mem_lem_1068 g').2.2 (aux_lem_17792 h3 (aux_mem_lem_1068 g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, aux_eq_lem_14076 h, mul_one] : α' = aux_sym_5088 γ * α)⟩)
theorem aux_lem_2551 (w : auxDef_6781) (aux_sym_4847 : auxDef_12116) (aux_sym_3549 : ringHomDef_30) (gp : coprimeDef_27) (cn : ringHomDef_80) (aux_sym_8265 : finsetDef_333) (up : auxDef_12269) (nb : ringHomDef_182) (aux_sym_638 : auxDef_7714) (aux_sym_6690 : auxDef_3143) (aux_sym_4243 : ringHomDef_26)
    (ge : auxDef_6879) (aux_sym_7758 : auxDef_3472) (aux_sym_8744 : auxDef_11567) : auxDef_13155 := aux_lem_25007 w aux_sym_8265 aux_sym_638 aux_sym_8744 up (aux_lem_10866 aux_sym_7758 gp) (aux_lem_22670 w aux_sym_4847 aux_sym_3549 cn nb aux_sym_6690 ge aux_sym_4243 (aux_lem_10866 aux_sym_7758 gp))
end aux_sym_6671.aux_sym_6390.aux_sym_7508
