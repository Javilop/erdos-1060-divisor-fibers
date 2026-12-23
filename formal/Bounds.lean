import Init

/-!
Local and aggregate price inequalities for the divisor-sum fibers.
A cost unit is 10^-12 nats. The integer coefficients are scaled by 4000.
-/
namespace Bounds

structure Row where
  r : Nat
  e : Nat
  back : Nat
  chain : Nat
  mainCost : Nat

def supply (e : Nat) : Nat := if e ≥ 3 then e else 0

def price (x : Row) : Prop :=
  3020 * x.chain + 980 * x.mainCost + 32 * supply x.e * 10^12 ≤
  (311 * x.r + 1370 * x.e + 32 * x.back) * 10^12

instance (x : Row) : Decidable (price x) := by unfold price; infer_instance

def check (xs : List Row) : Bool := xs.all fun x => decide (price x)

theorem ofCheck (xs : List Row) (h : check xs = true) : ∀ x ∈ xs, price x := by
  intro x hx
  unfold check at h
  have he := List.all_eq_true.mp h x hx
  exact of_decide_eq_true he

/-- After summing the row inequalities, clear a common denominator.
    A is total capacity, B is the height excess, V the exponent sum,
    S and R the supply and reciprocal loads. E and D absorb the
    exceptional charges and the o(L) allowance on total height.
    Extra is measured in units of 1/4000 after mixing the two codes. -/
theorem aggregate (L A B V C M S R E D Extra H : Nat)
    (hPrice : 3020*C + 980*M + 32*S ≤ 311*A + 1370*V + 32*R)
    (hBack : R ≤ S + B + E)
    (hExtra : Extra ≤ 245*B)
    (hCodes : 4000*H ≤ 3020*C + 980*M + Extra)
    (hHeight : A + B ≤ L + D)
    (hExponent : 2*V ≤ L) :
    4000*H ≤ 996*L + 311*D + 32*E := by omega

/-- Additional bit events have probability (d-i)/((1+i)(1+d)).
    The all-integral inequality below uses d ≥ i. -/
theorem overflow (i d : Nat) (h : i ≤ d) : 4*i ≤ (1+i)*(1+d) := by
  suffices hh : 4*i ≤ (1+i)*(1+i) from Nat.le_trans hh (by
    exact Nat.mul_le_mul_left (1+i) (Nat.add_le_add_left h 1))
  cases i with
  | zero => decide
  | succ n =>
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

end Bounds
