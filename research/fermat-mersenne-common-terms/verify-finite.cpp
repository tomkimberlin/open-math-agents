// Compile with C++17 and link -lgmpxx -lgmp. Index j corresponds to the Fermat index 4^j.
#include <gmpxx.h>
#include <stdexcept>
#include <iostream>
#include <string>

void require(bool condition) {
    if (!condition) throw std::runtime_error("failed certificate");
}
mpz_class power_mod(const mpz_class &base, const mpz_class &exponent, const mpz_class &modulus) {
    mpz_class result;
    mpz_powm(result.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), modulus.get_mpz_t());
    return result;
}
void fermat_factor(unsigned j, const mpz_class &divisor) {
    const unsigned t=1u<<(2*j);
    mpz_class exponent=mpz_class(1)<<t;
    require(divisor>1 && mpz_sizeinbase(divisor.get_mpz_t(),2)<=exponent);
    require(power_mod(2,exponent,divisor)==divisor-1);
    std::cout<<"j="<<j<<" proper Fermat-number divisor "<<divisor<<std::endl;
}
void exponent_factor(unsigned j, unsigned divisor) {
    const unsigned t=1u<<(2*j);
    mpz_class d=divisor;
    require(divisor>3 && mpz_sizeinbase(d.get_mpz_t(),2)<t);
    require(power_mod(2,t,d)==d-3);
    std::cout<<"j="<<j<<" proper Mersenne-exponent divisor "<<divisor<<std::endl;
}
void fermat_witness(unsigned j, unsigned long low32) {
    const unsigned t=1u<<(2*j);
    const mpz_class n=(mpz_class(1)<<t)+3;
    mpz_class residue=power_mod(2,n-1,n);
    require(n%2==1 && residue!=1);
    mpz_class low;
    mpz_fdiv_r_2exp(low.get_mpz_t(),residue.get_mpz_t(),32);
    require(low==low32);
    std::cout<<"j="<<j<<" exponent fails the base-two Fermat test, low 32 residue bits "<<low<<std::endl;
}
int main() {
    fermat_factor(2,mpz_class("825753601"));
    fermat_factor(3,mpz_class("2634732075339197803231444993"));
    exponent_factor(4,19);
    exponent_factor(5,79);
    fermat_witness(6,3206820825UL);
    exponent_factor(7,19);
    exponent_factor(8,4269217);
    fermat_witness(9,4069297605UL);
    exponent_factor(10,19);
    exponent_factor(11,79);
    exponent_factor(12,7549);
    exponent_factor(13,19);
}
